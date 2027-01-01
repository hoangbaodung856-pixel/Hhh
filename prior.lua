-- ==========================================================
-- LOG JUMP FLY | mobile (Delta) - GUI gọn: AUTO FARM + Speed(90) + Height(14)
-- AUTO: chỉ bám/thả qua IceBlock đang trôi -> nhặt dê -> căn giữa, hạ xuống đất, đi bộ về đích
-- tự động bấm PlayerGui.Finish.EndScreenBG.Container.PlayAgain.Button khi hiện lên màn hình
-- chạy lại script sẽ tự gỡ bản cũ
-- ==========================================================
if not game:IsLoaded() then game.Loaded:Wait() end

local Players = game:GetService("Players")
local RunService = game:GetService("RunService")
local UIS = game:GetService("UserInputService")
local Workspace = game:GetService("Workspace")
local GuiService = game:GetService("GuiService")
local LocalPlayer = Players.LocalPlayer

local lastX, autoSlow = 0, true
local autoRestart, baseY = true, nil
local GOAT_AHEAD, GOAT_BACK = 140, 20
local GOAT_REVISIT = 25

local MIN_HOP_AHEAD = 10
local MAX_HOP_AHEAD = 260
local HOP_COOLDOWN = 2.5
local HOP_DROP_SEC = 0.35
local HOP_FALL_TIMEOUT = 1.8
local MAX_Z_DIFF = 55

local WALK_DIST = 150
local walking, lastJump = false, 0
local vim = game:GetService("VirtualInputManager")
local wHeld = false
local function setW(down)
    if wHeld == down then return end
    wHeld = down
    pcall(function() vim:SendKeyEvent(down, Enum.KeyCode.W, false, game) end)
end

local lastState, runStart = nil, os.clock()
local centerZ, lastCenterT = nil, 0
local lastClickT = 0
local courseZ = nil
local lastLandChk, landZ, dropY = 0, nil, nil

for _, k in ipairs({"LJ_STOP", "LJ2_STOP", "LJ3_STOP", "LJ4_STOP"}) do
    if getgenv and getgenv()[k] then pcall(getgenv()[k]) end
end

local alive = true
local enabled, goatOn = false, true
local hopMode = "fly"
local flySpeed = 90
local flyHeight = 14
local rollbacks = 0
local goats, visited = {}, {}
local obstacles, obsCooldown = {}, {}
local obsLastPos, obsVel = setmetatable({}, {__mode = "k"}), setmetatable({}, {__mode = "k"})
local lastScan, lastObsScan = -1e9, -1e9
local activeObs = nil
local dropPhase = nil
local phaseDeadline = 0
local grabbing, holdPos = false, nil
local flyY, lastExpected = nil, nil
local saved = setmetatable({}, {__mode = "k"})
local statusText = "Sẵn sàng"
local conn

local function notify(title, text, dur)
    pcall(function() game:GetService("StarterGui"):SetCore("SendNotification", {Title = title, Text = text, Duration = dur or 3}) end)
end

local function getMyChar()
    local f = Workspace:FindFirstChild("Characters")
    return (f and f:FindFirstChild(LocalPlayer.Name)) or LocalPlayer.Character
end
local function getRoot(c)
    return c and (c:FindFirstChild("HumanoidRootPart") or c.PrimaryPart or c:FindFirstChildWhichIsA("BasePart"))
end
local function pivotOf(i)
    local ok, cf = pcall(function() return i:GetPivot() end)
    return ok and cf or nil
end
local function goatCount() return LocalPlayer:GetAttribute("LogGoats") or 0 end

local function setNoclip(c, on)
    if on then
        for _, p in ipairs(c:GetDescendants()) do
            if p:IsA("BasePart") and p.CanCollide then saved[p] = true; p.CanCollide = false end
        end
    else
        for p in pairs(saved) do
            if p.Parent then p.CanCollide = true end
            saved[p] = nil
        end
    end
end

-- Chỉ nhận băng (IceBlock), bỏ qua Trunk
local function isIceModel(m)
    if not m:IsA("Model") then return false end
    local n = m.Name:lower()
    if n == "iceblock" or n:find("ice", 1, true) then
        return true
    end
    for _, d in ipairs(m:GetDescendants()) do
        if d:IsA("BasePart") and d.Name:lower():find("ice", 1, true) then
            return true
        end
    end
    return false
end

local function obstacleRawPos(m)
    local cf = pivotOf(m)
    if cf then return cf.Position end
    local p = m:FindFirstChildWhichIsA("BasePart", true)
    return p and p.Position
end

local function obstacleVelocity(m)
    local p = m:FindFirstChildWhichIsA("BasePart", true)
    local v = p and p.AssemblyLinearVelocity or Vector3.zero
    if v.Magnitude < 0.2 and obsVel[m] then return obsVel[m] end
    return v
end

local function scanObstacles(now)
    obstacles = {}
    local gen = Workspace:FindFirstChild("Generated")
    local obsFolder = gen and gen:FindFirstChild("Obstacles")
    if not obsFolder then return end

    local function track(m)
        obstacles[#obstacles + 1] = m
        local pos = obstacleRawPos(m)
        if pos then
            local prev = obsLastPos[m]
            if prev and prev.t and now > prev.t then
                local est = (pos - prev.p) / math.max(now - prev.t, 0.05)
                if est.Magnitude < 120 then obsVel[m] = est end
            end
            obsLastPos[m] = {p = pos, t = now}
        end
    end

    for _, child in ipairs(obsFolder:GetChildren()) do
        if isIceModel(child) then
            track(child)
        elseif child:IsA("Folder") or child:IsA("Model") then
            for _, d in ipairs(child:GetDescendants()) do
                if isIceModel(d) then track(d) end
            end
        end
    end
end

local function obstacleSurfacePos(m, char, leadSec)
    local pos = obstacleRawPos(m)
    if not pos then return nil end
    local vel = obstacleVelocity(m)
    local pred = pos + vel * (leadSec or 0)
    local params = RaycastParams.new()
    params.FilterDescendantsInstances = {char}
    params.FilterType = Enum.RaycastFilterType.Exclude
    local hit = Workspace:Raycast(pos + Vector3.new(0, 35, 0), Vector3.new(0, -90, 0), params)
    local topY = (hit and hit.Instance and hit.Instance:IsDescendantOf(m)) and hit.Position.Y or (pos.Y + 2)
    local hover = 3
    pcall(function() hover = char:GetExtentsSize().Y / 2 + 0.5 end)
    return Vector3.new(pred.X, topY + hover, pred.Z), vel
end

local function pickNearestObstacle(cur, dirX, finishX)
    local now = os.clock()
    local refZ = courseZ or cur.Z
    local best, bestDist = nil, math.huge
    for _, m in ipairs(obstacles) do
        if m.Parent and (not obsCooldown[m] or now - obsCooldown[m] >= HOP_COOLDOWN) then
            local p = obstacleRawPos(m)
            if p then
                local pPred = p + obstacleVelocity(m) * 0.45
                local ahead = (pPred.X - cur.X) * dirX
                local leftToFinish = (finishX - pPred.X) * dirX
                if ahead >= MIN_HOP_AHEAD and ahead <= MAX_HOP_AHEAD and leftToFinish > 10 and math.abs(pPred.Z - refZ) <= MAX_Z_DIFF then
                    local d = (pPred - cur).Magnitude
                    if d < bestDist then best, bestDist = m, d end
                end
            end
        end
    end
    return best
end

local function scanGoats()
    goats = {}
    local gen = Workspace:FindFirstChild("Generated")
    if not gen then return end
    for _, d in ipairs(gen:GetDescendants()) do
        if d:IsA("Model") and d.Name == "Goat" then goats[#goats + 1] = d end
    end
end

local function goatPos(g)
    local hb = g:FindFirstChild("Hitbox")
    if hb and hb:IsA("BasePart") then return hb.Position end
    local cf = pivotOf(g)
    return cf and cf.Position
end

local function pickGoat(cur)
    if not goatOn then return nil end
    local best, bd
    for _, g in ipairs(goats) do
        if g.Parent and not (visited[g] and os.clock() - visited[g] < GOAT_REVISIT) then
            local gp = goatPos(g)
            if gp then
                local dx = gp.X - cur.X
                if dx >= -GOAT_BACK and dx <= GOAT_AHEAD then
                    local d = (gp - cur).Magnitude
                    if not bd or d < bd then best, bd = g, d end
                end
            end
        end
    end
    return best
end

local function grab(g)
    local root = getRoot(getMyChar())
    local before = goatCount()
    local function got() return goatCount() > before end
    task.wait(0.5)
    if got() then return end
    if firetouchinterest and root then
        for _, p in ipairs(g:GetDescendants()) do
            if p:IsA("BasePart") then pcall(firetouchinterest, root, p, 0) end
        end
        task.wait(0.1)
        for _, p in ipairs(g:GetDescendants()) do
            if p:IsA("BasePart") then pcall(firetouchinterest, root, p, 1) end
        end
        task.wait(0.5)
        if got() then return end
    end
    if fireproximityprompt then
        for _, pr in ipairs(g:GetDescendants()) do
            if pr:IsA("ProximityPrompt") then pcall(fireproximityprompt, pr) end
        end
        task.wait(0.5)
    end
end

local function isLand(hit)
    return hit ~= nil and hit.Instance ~= nil and hit.Instance.Name == "FinishRock"
end

local function rayDown(x, z, c)
    local params = RaycastParams.new()
    params.FilterDescendantsInstances = {c}
    params.FilterType = Enum.RaycastFilterType.Exclude
    return Workspace:Raycast(Vector3.new(x, 400, z), Vector3.new(0, -800, 0), params)
end

local function landCenterZ(x, refZ, c)
    local runs, curRun = {}, nil
    for dz = -60, 60, 3 do
        local z = refZ + dz
        if isLand(rayDown(x, z, c)) then
            if not curRun then curRun = {z, z}; runs[#runs + 1] = curRun else curRun[2] = z end
        else curRun = nil end
    end
    local best, bd
    for _, r in ipairs(runs) do
        local d = (refZ < r[1]) and (r[1] - refZ) or (refZ > r[2] and (refZ - r[2]) or 0)
        if not bd or d < bd then best, bd = r, d end
    end
    return best and (best[1] + best[2]) / 2 or nil
end

local function shownUp(o, pg)
    local p = o
    while p and p ~= pg do
        if p:IsA("GuiObject") then
            if not p.Visible then return false end
            if p.AbsoluteSize.X <= 1 or p.AbsoluteSize.Y <= 1 then return false end
        end
        if p:IsA("ScreenGui") and not p.Enabled then return false end
        if p:IsA("LayerCollector") and not p.Enabled then return false end
        p = p.Parent
    end
    return true
end

local function findPlayAgain()
    local pg = LocalPlayer:FindFirstChild("PlayerGui"); if not pg then return nil end
    local finishGui = pg:FindFirstChild("Finish")
    local endBg = finishGui and finishGui:FindFirstChild("EndScreenBG")
    local container = endBg and endBg:FindFirstChild("Container")
    local playAgain = container and container:FindFirstChild("PlayAgain")
    local btn = playAgain and playAgain:FindFirstChild("Button")
    if btn and btn:IsA("GuiButton") and shownUp(btn, pg) then
        return btn
    end
    return nil
end

local function pressGui(b)
    local fired = false
    if getconnections then
        for _, sig in ipairs({"Activated", "MouseButton1Click", "MouseButton1Down", "MouseButton1Up"}) do
            local ok, cons = pcall(getconnections, b[sig])
            if ok and cons then
                for _, c in ipairs(cons) do
                    if pcall(function() c:Fire() end) then fired = true end
                end
            end
        end
    end
    if not fired and firesignal then
        pcall(function() firesignal(b.Activated); fired = true end)
        pcall(function() firesignal(b.MouseButton1Click); fired = true end)
    end
    if not fired and GuiService then
        pcall(function() GuiService.SelectedObject = b end)
    end
end

task.spawn(function()
    while alive do
        task.wait(0.35)
        if autoRestart and os.clock() - lastClickT > 1.8 then
            local b = findPlayAgain()
            if b then
                lastClickT = os.clock()
                pressGui(b)
                statusText = "Đã bấm PlayAgain"
            end
        end
    end
end)

local function clearHopTarget()
    activeObs, dropPhase, phaseDeadline = nil, nil, 0
end

local function isGroundedOnIce(c, root, obs)
    local hum = c:FindFirstChildOfClass("Humanoid")
    if hum and hum.FloorMaterial ~= Enum.Material.Air then return true end
    if not root then return false end
    local params = RaycastParams.new()
    params.FilterDescendantsInstances = {c}
    params.FilterType = Enum.RaycastFilterType.Exclude
    local hit = Workspace:Raycast(root.Position, Vector3.new(0, -6.5, 0), params)
    if hit and hit.Instance then
        if (obs and hit.Instance:IsDescendantOf(obs)) or hit.Instance.Name:lower():find("ice", 1, true) then
            return true
        end
    end
    return false
end

local function onHeartbeat(dt)
    local c = getMyChar()
    local cf = c and pivotOf(c)
    local finishX = Workspace:GetAttribute("LogFinishX")
    if not (c and cf and finishX) then statusText = "Chưa vào Log Jump"; return end
    local cur = cf.Position

    if lastExpected then
        if (cur - lastExpected).Magnitude > 6 then
            rollbacks += 1
            walking = false; setW(false)
            clearHopTarget()
            if enabled and autoSlow and lastState == "Running" and LocalPlayer:GetAttribute("LogState") == "Running" and cur.X < lastX - 30 then
                flySpeed = math.max(30, flySpeed - 10)
                flyY = nil
            end
        end
        lastExpected = nil
    end
    lastX = cur.X

    local st = LocalPlayer:GetAttribute("LogState")
    if st ~= lastState then
        lastState = st
        walking = false; setW(false)
        clearHopTarget()
        if st == "Running" then runStart = os.clock(); rollbacks = 0 end
        if st == "Ready" then baseY, flyY, visited, centerZ = nil, nil, {}, nil end
        if st == "Ready" or (st == "Running" and not courseZ) then courseZ = cur.Z end
        if st == "Finished" then courseZ = nil end
    end

    if not enabled then
        setNoclip(c, false)
        clearHopTarget()
        statusText = "OFF | Dê: " .. goatCount()
        return
    end

    if st == "Finished" then
        walking = false; setW(false); setNoclip(c, false)
        clearHopTarget()
        statusText = "XONG | Chờ PlayAgain"
        return
    end

    local now = os.clock()
    if now - lastScan > 1 then lastScan = now; scanGoats() end
    if now - lastObsScan > 0.35 then lastObsScan = now; scanObstacles(now) end

    local root = getRoot(c)
    if not baseY then baseY = cur.Y end
    flyY = baseY + flyHeight

    local function place(pos, lookDir)
        local look = lookDir and Vector3.new(lookDir.X, 0, lookDir.Z) or Vector3.zero
        local newCF = look.Magnitude > 0.1 and CFrame.lookAt(pos, pos + look) or (cf - cf.Position + pos)
        pcall(function()
            c:PivotTo(newCF)
            if root then
                root.AssemblyLinearVelocity = Vector3.zero
                root.AssemblyAngularVelocity = Vector3.zero
            end
        end)
        lastExpected = pos
    end

    if grabbing then
        setNoclip(c, true)
        if holdPos then place(holdPos) end
        statusText = "Nhặt dê..."
        return
    end

    local startX = Workspace:GetAttribute("LogStartX") or (finishX - 900)
    local dirX = finishX >= startX and 1 or -1
    local remain = (finishX - cur.X) * dirX

    if cur.X >= finishX - 2 then
        walking = false; setW(false); clearHopTarget()
        local params = RaycastParams.new()
        params.FilterDescendantsInstances = {c}
        params.FilterType = Enum.RaycastFilterType.Exclude
        local hit = Workspace:Raycast(cur + Vector3.new(0, 5, 0), Vector3.new(0, -400, 0), params)
        if hit then
            local hover = 3
            pcall(function() hover = c:GetExtentsSize().Y / 2 + 0.5 end)
            place(hit.Position + Vector3.new(0, hover, 0))
        end
        setNoclip(c, false)
        if not autoRestart then enabled, flyY, baseY = false, nil, nil end
        return
    end

    if walking and remain > WALK_DIST + 60 then walking = false; setW(false) end

    if not walking and remain <= 120 then
        clearHopTarget()
        if now - lastLandChk > 0.15 then
            lastLandChk = now
            landZ = nil
            local zc = landCenterZ(cur.X + 8, courseZ or cur.Z, c)
            if zc and isLand(rayDown(cur.X + 3, zc, c)) and isLand(rayDown(cur.X + 8, zc, c)) then landZ = zc end
        end
        if landZ then
            if math.abs(cur.Z - landZ) > 2 then
                local sz = math.min(math.abs(landZ - cur.Z), 20 * dt)
                place(cur + Vector3.new(0, 0, (landZ > cur.Z and 1 or -1) * sz))
                statusText = "Căn giữa về đích..."
                return
            end
            local hit = rayDown(cur.X + 6, landZ, c)
            if isLand(hit) then
                local hover = 3
                pcall(function() hover = c:GetExtentsSize().Y / 2 + 0.5 end)
                place(hit.Position + Vector3.new(0, hover, 0), Vector3.new(dirX, 0, 0))
                setNoclip(c, false)
                walking, centerZ, dropY = true, landZ, hit.Position.Y
                return
            end
        end
    end

    if walking and dropY and cur.Y < dropY - 8 then
        walking = false; setW(false)
        statusText = "Rớt nước - bay lại..."
        return
    end

    if walking then
        setW(true)
        if now - lastCenterT > 0.3 then
            lastCenterT = now
            centerZ = landCenterZ(cur.X + dirX * 12, courseZ or cur.Z, c) or centerZ
        end
        local hum = c:FindFirstChildOfClass("Humanoid")
        if hum then
            pcall(function() hum:MoveTo(Vector3.new(cur.X + dirX * 15, cur.Y, centerZ or cur.Z)) end)
            local v = root and root.AssemblyLinearVelocity or Vector3.zero
            if Vector3.new(v.X, 0, v.Z).Magnitude < 3 and now - lastJump > 1.2 then
                lastJump = now
                hum.Jump = true
            end
        end
        statusText = string.format("Đi bộ (%.0f)", remain)
        return
    end

    if dropPhase == "falling" then
        setNoclip(c, false)
        if activeObs and activeObs.Parent then
            local surf = obstacleSurfacePos(activeObs, c, 0.08)
            if surf and root then
                local horizErr = Vector2.new(surf.X - cur.X, surf.Z - cur.Z).Magnitude
                if horizErr > 10 then
                    local nudge = Vector3.new(surf.X, cur.Y, surf.Z) - cur
                    local step = math.min(nudge.Magnitude, 30 * dt)
                    pcall(function() c:PivotTo(cf + Vector3.new(nudge.Unit.X * step, 0, nudge.Unit.Z * step)) end)
                end
            end
        end
        if isGroundedOnIce(c, root, activeObs) then
            dropPhase = "landed"
            phaseDeadline = now + HOP_DROP_SEC
            statusText = "Đã chạm băng"
            return
        end
        if now >= phaseDeadline then clearHopTarget() else statusText = "Đang thả rơi..."; return end
    elseif dropPhase == "landed" then
        setNoclip(c, false)
        if now >= phaseDeadline then clearHopTarget() else statusText = "Trôi cùng băng"; return end
    end

    local g = pickGoat(cur)
    if g then
        setNoclip(c, true)
        local goal = goatPos(g)
        local delta = goal - cur
        if delta.Magnitude < 2 then
            grabbing, holdPos = true, goal
            task.spawn(function()
                pcall(grab, g)
                visited[g] = os.clock()
                grabbing, holdPos = false, nil
            end)
            return
        end
        local step = math.min(delta.Magnitude, flySpeed * dt)
        place(cur + delta.Unit * step, delta)
        statusText = "Bay nhặt dê"
        return
    end

    if not activeObs or not activeObs.Parent then
        activeObs = pickNearestObstacle(cur, dirX, finishX)
        if activeObs then
            obsCooldown[activeObs] = now
            if hopMode == "tele" then
                local surf = obstacleSurfacePos(activeObs, c, 0.25)
                if surf then
                    setNoclip(c, false)
                    place(surf + Vector3.new(0, 2.5, 0), Vector3.new(dirX, 0, 0))
                    dropPhase = "falling"
                    phaseDeadline = now + HOP_FALL_TIMEOUT
                    statusText = "Tele -> thả băng"
                    return
                end
            end
        end
    end

    if activeObs and activeObs.Parent then
        local surf, vel = obstacleSurfacePos(activeObs, c, 0.18)
        local rawPos = obstacleRawPos(activeObs)
        if surf and rawPos then
            if (rawPos.X - cur.X) * dirX < -24 then
                clearHopTarget()
            else
                local horizDist = Vector2.new(rawPos.X - cur.X, rawPos.Z - cur.Z).Magnitude
                if horizDist <= 7.5 then
                    setNoclip(c, false)
                    dropPhase = "falling"
                    phaseDeadline = now + HOP_FALL_TIMEOUT
                    lastExpected = nil
                    statusText = "Thả xuống băng"
                    return
                end
                setNoclip(c, true)
                local aboveTarget = Vector3.new(surf.X, math.max(flyY, surf.Y + 6), surf.Z)
                local delta = aboveTarget - cur
                local effSpeed = flySpeed + math.max(0, vel.X * dirX * 0.5)
                local step = math.min(delta.Magnitude, effSpeed * dt)
                place(cur + delta.Unit * step, delta)
                statusText = string.format("Bay -> băng (%.0f)", horizDist)
                return
            end
        else
            clearHopTarget()
        end
    end

    setNoclip(c, true)
    local goal = (cur.Y < flyY - 1) and Vector3.new(cur.X, flyY, cur.Z) or Vector3.new(finishX, flyY, cur.Z)
    local delta = goal - cur
    local step = math.min(delta.Magnitude, flySpeed * dt)
    place(cur + delta.Unit * step, delta)
    statusText = "Đang tiến"
end

conn = RunService.Heartbeat:Connect(function(dt) pcall(onHeartbeat, dt) end)

-- ===================== GUI GỌN =====================
local function uiParent()
    if gethui then local ok, h = pcall(gethui); if ok and h then return h end end
    return LocalPlayer:WaitForChild("PlayerGui")
end

local gui = Instance.new("ScreenGui")
gui.Name = "LogJumpFly"; gui.ResetOnSpawn = false; gui.IgnoreGuiInset = true; gui.DisplayOrder = 998
gui.Parent = uiParent()

local frame = Instance.new("Frame")
frame.Size = UDim2.fromOffset(220, 152)
frame.Position = UDim2.new(0, 14, 0.22, 0)
frame.BackgroundColor3 = Color3.fromRGB(20, 22, 26)
frame.BackgroundTransparency = 0.06
frame.Active = true
frame.Parent = gui
Instance.new("UICorner", frame).CornerRadius = UDim.new(0, 10)
local stroke = Instance.new("UIStroke", frame)
stroke.Color = Color3.fromRGB(0, 214, 232)
stroke.Thickness = 1.4
stroke.Transparency = 0.25

local title = Instance.new("TextLabel")
title.Size = UDim2.new(1, -16, 0, 22)
title.Position = UDim2.fromOffset(8, 4)
title.BackgroundTransparency = 1
title.Text = "LOG JUMP (ICE)"
title.TextColor3 = Color3.fromRGB(235, 240, 245)
title.Font = Enum.Font.GothamBold
title.TextSize = 12
title.TextXAlignment = Enum.TextXAlignment.Left
title.Parent = frame

local statusLbl = Instance.new("TextLabel")
statusLbl.Size = UDim2.new(1, -16, 0, 18)
statusLbl.Position = UDim2.fromOffset(8, 24)
statusLbl.BackgroundTransparency = 1
statusLbl.Text = "OFF | Dê: 0"
statusLbl.TextColor3 = Color3.fromRGB(255, 195, 90)
statusLbl.Font = Enum.Font.GothamBold
statusLbl.TextSize = 11
statusLbl.TextXAlignment = Enum.TextXAlignment.Left
statusLbl.Parent = frame

local autoBtn = Instance.new("TextButton")
autoBtn.Size = UDim2.new(1, -16, 0, 38)
autoBtn.Position = UDim2.fromOffset(8, 48)
autoBtn.BackgroundColor3 = Color3.fromRGB(38, 42, 48)
autoBtn.TextColor3 = Color3.fromRGB(240, 244, 248)
autoBtn.Font = Enum.Font.GothamBold
autoBtn.TextSize = 13
autoBtn.Text = "AUTO FARM: OFF"
autoBtn.AutoButtonColor = false
autoBtn.Parent = frame
Instance.new("UICorner", autoBtn).CornerRadius = UDim.new(0, 8)

local function mkBox(placeholder, defaultVal, xPos)
    local box = Instance.new("TextBox")
    box.Size = UDim2.fromOffset(98, 44)
    box.Position = UDim2.fromOffset(xPos, 96)
    box.BackgroundColor3 = Color3.fromRGB(30, 34, 40)
    box.TextColor3 = Color3.fromRGB(255, 255, 255)
    box.PlaceholderText = placeholder
    box.PlaceholderColor3 = Color3.fromRGB(130, 140, 150)
    box.Text = tostring(defaultVal)
    box.Font = Enum.Font.GothamBold
    box.TextSize = 13
    box.ClearTextOnFocus = false
    box.Parent = frame
    Instance.new("UICorner", box).CornerRadius = UDim.new(0, 8)
    local bStroke = Instance.new("UIStroke", box)
    bStroke.Color = Color3.fromRGB(70, 78, 90)
    bStroke.Thickness = 1
    return box
end

local speedBox = mkBox("Tốc độ", flySpeed, 8)
local heightBox = mkBox("Độ cao", flyHeight, 114)

local function applyInputs()
    local sp = tonumber(speedBox.Text)
    if sp then flySpeed = math.clamp(sp, 10, 300) end
    speedBox.Text = tostring(flySpeed)

    local ht = tonumber(heightBox.Text)
    if ht then flyHeight = math.clamp(ht, 2, 250); flyY = nil end
    heightBox.Text = tostring(flyHeight)
end

speedBox.FocusLost:Connect(applyInputs)
heightBox.FocusLost:Connect(applyInputs)

autoBtn.Activated:Connect(function()
    applyInputs()
    enabled = not enabled
    flyY, baseY = nil, nil
    walking = false
    setW(false)
    clearHopTarget()
    autoBtn.Text = enabled and "AUTO FARM: ON" or "AUTO FARM: OFF"
    autoBtn.BackgroundColor3 = enabled and Color3.fromRGB(0, 155, 195) or Color3.fromRGB(38, 42, 48)
end)

task.spawn(function()
    while alive do
        task.wait(0.2)
        statusLbl.Text = string.format("%s | Dê: %d", statusText, goatCount())
    end
end)

local dragging, dragStart, startPos = false, nil, nil
frame.InputBegan:Connect(function(input)
    if input.UserInputType == Enum.UserInputType.Touch or input.UserInputType == Enum.UserInputType.MouseButton1 then
        dragging, dragStart, startPos = true, input.Position, frame.Position
    end
end)
UIS.InputChanged:Connect(function(input)
    if dragging and (input.UserInputType == Enum.UserInputType.Touch or input.UserInputType == Enum.UserInputType.MouseMovement) then
        local d = input.Position - dragStart
        frame.Position = UDim2.new(startPos.X.Scale, startPos.X.Offset + d.X, startPos.Y.Scale, startPos.Y.Offset + d.Y)
    end
end)
UIS.InputEnded:Connect(function(input)
    if input.UserInputType == Enum.UserInputType.Touch or input.UserInputType == Enum.UserInputType.MouseButton1 then dragging = false end
end)

local function stop()
    alive = false; enabled = false
    setW(false)
    if conn then conn:Disconnect() end
    local c = getMyChar()
    if c then pcall(setNoclip, c, false) end
    pcall(function() gui:Destroy() end)
end
if getgenv then getgenv().LJ4_STOP = stop end

notify("Log Jump", "Chỉ bám băng | Tốc độ 90 | Cao 14", 4)
