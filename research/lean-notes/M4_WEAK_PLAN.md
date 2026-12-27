# M4 (weak) 余下步骤的计划

依纸面 technical.tex "A growing-degree test and a finite minimization" 与 growing.tex le:gr-identities 的证明。本文件只列机器验证尚缺的步骤与其纸面来源；已验证部分见 [MINIMAL_PROOF_SET.md](MINIMAL_PROOF_SET.md) 的 M4 一节。

## 已有的骨架（机器验证）

- 试探的逐 $r$ 恒等式：`trial_slab`（M4TrialSlab）、`level_split`（M4LevelSplit）。
- 按检验级重排：`grades_sum`、`levelRd_split`（M4TrialGrades）。
- 每个检验级 $i<m$：`grade_full` 给出主项 $b_0j!\varphi(\mathcal PZ_i-B_{\rm loc}Z_i)-b_0j!\varphi(\mathcal PZ_{i,P_*})-3n\varepsilon j!\langle h,E\mathsf PZ_i\rangle-3b_0(j+2)!\langle\mathsf Rh,\sum\mathsf DZ_{i+1}\rangle$ 与误差（`grade_same`、`grade_desc`）。$\mathcal P-B_{\rm loc}$ 经 `grade_loc_split` 交给 `gr_shift_second`、`gr_loc_second`。

## 量级（核对后）

两腿读数常数 $A\le n^{-1/2}\cdot$粗因子（`twoA_le`，M4DescNegl 说明）。`rec_read193_size`：$\beta\le A\,\mathrm{brk}(nT)+\mathrm{physRowConst}\,T\,S$，取 $nT=U_*=n^{1/10000}$。

| 项 | 系数 | 用读数界 $\beta$ 的大小 | 结论 |
|---|---|---|---|
| Gram 两腿项 $3b_0(j+2)!\langle\mathsf Rh,\sum\mathsf DZ_{i+1}\rangle$ | $3b_0$ | $b_0(\varepsilon\,\mathrm{brk}(U_*)+U_*\varepsilon X)$ | 可忽略：`allPairs_read`+`rec_read193_size` |
| 选定漂移 $3n\varepsilon j!\langle h,E\mathsf PZ_i\rangle$，远段与窗内插入 | $n\varepsilon$ | $b_0\,\mathrm{brk}(U_*)$、$b_0^2U_*/n$ | 可忽略：`selected_q`+`rec_read193_size` |
| 选定漂移，窗内最新升次 | $n\varepsilon$ | $n\varepsilon\cdot(U_*/n)\cdot n\varepsilon X=b_0U_*X$ | **不可忽略**，须按纸面用 gr-weak |
| $E$ 对选定漂移的修正 $-3\varepsilon\,\mathrm{allPairs}$ 与 $O(\varepsilon^2r)$ | $3b_0$、$b_0\varepsilon r$ | 同第一行 | 可忽略 |

## 选定漂移的窗内升次项（纸面 gr-identities 证明第 2–3 段，le:second-order 末段）

纸面："When a same-degree first-order term reads and returns two position legs, at least one remaining new leg sits at a fixed offset from the same base point, and Lemma gr-weak pays $n^{-1/2}$ times a coarse factor." 写 $W=\int_{r-T}^re^{(r-u)(n\mathsf C-s)}n\varepsilon\mathsf RY(u)\,du$（$Y=Z_{i-1}$）。按读的腿对 $s$ 分三种情形：

1. **$s$ 为两条旧腿**：读数移到上一级（`two_old_slab`、M4TwoOld），由 $Y$ 的两腿常数给出 $b_0U_*\varepsilon$ 量级，可忽略。
2. **一新一旧**：le:twoleg，`two_meet_one`（M4TwoMeet），升次腿与旧腿在上一级读出，得 $n^{-1/2}$。
3. **两条新腿**：$\langle h,\mathsf D_s(C^T)_qe^{t\mathsf C}E_J w\rangle=\sum_l\sum_im_{il}m'_{il}\langle D_{(s,j_3)}[a_i,a_i,c_l]h,w_l\rangle$，第三条新腿的传播列 $c_l(t)$ 按行展开，$|m_{il}|\le C_le^{t\kappa}e^{-\mu\,\mathrm{dist}}$。截到距离 $R=n^{2/10000}$（$t\le U_*$ 时尾部 $e^{C(1+t)-cR}$），三腿检验 $\le$`dRead`$(h)\le n^{-1/2}$粗因子（`slab_gr_weak` 第一式），枚举偏移 $\le(2R+1)^{O(1)}$。

**核对后的量级（2026-12-25）**：两个 $n\varepsilon$（选定漂移与升次）配合 $du=d\tau/n$ 合成 $b_0\int_0^{U_*}\langle h,\mathsf P e^{\tau\mathsf C}\mathsf RY\rangle d\tau$，逐点按腿对分：
- 两新腿：`two_new_read`，$(1+\tau)^{O(1)}d(h)\|Y\|$，$d(h)\le n^{-1/2}$粗因子。
- 一新一旧：纸面 "reading the rise leg and the old leg at the previous level gains $n^{-1/2}$"：新腿列经 $m_{il}$ 接回 $Y$ 在 $l$ 处的动量槽，与旧腿合成 $Y$ 的两腿读数（上一级常数 $A_{i-1}$，`TwoRd`）。现有 `two_meet_one`/`twoRd_rise` 的新腿项只给 $arepsilon X$（乘 $n\varepsilon$ 后 $b_0X$，不小），不能代替，须新写。
- 两旧腿：$Y$ 传播 $\tau$ 后在旧腿的读数，`TwoRd`$(Y)$ 给 $A_{i-1}$。
- 漂移腿 $D^T$ 移到读数列上：位置行经漂移成动量行（`PositionDriftSign`），仍是 `rdCol` 形式。

需要的新引理（依次）：
- (a) `pairD` 配对化为同点读数：$\langle h,\mathsf D_sW\rangle=\sum_i\langle R_ih,R_iW\rangle$（`pairD_symm` 已有对称性）。
- (b) 两新腿情形的恒等式：把 $R_i\,(C^T)_q\,e^{t\mathsf C}E_J$ 写成 $h$ 的三腿读数（列 $a_i,a_i,c_l$）与 $w_l$ 的配对。
- (c) 传播列按读数行展开，截断到有限偏移，配合 `dRead` 的偏移映射 $\tau$（`OptInj`）。
- (d) 时间窗积分与 $n\varepsilon$ 系数：得 $b_0U_*\,n^{-1/2}(2R+1)^{O(1)}$粗因子。
- (e) 三种情形合并为 $|n\varepsilon\langle h,\mathsf PW\rangle|$ 的界。

**机器验证进度（2026-12-25）**：(a)–(e) 已完成。逐点三种情形：`rise_two_new`、`rise_one_old`、`rise_two_old`，合并为 `rise_any_pair`。对读对、漂移腿、$\sigma$ 求和得 `rise_selected`，窗口积分得 `window_selected`。远段与插入窗经零时读数（`sel_read`、`sel_far_ins`）。升次层 `sel_level`、求和层 `sel_sum_level`（`slabSum_duh`）。$E$ 修正 `sel_E`，检验级的选定漂移项 `sel_grade`。余下只是代入各 `TwoRd` 常数、范数界与 `slab_gr_weak` 的 $d(h)$ 界（总装时做）。

## 其余步骤

**进度（2026-12-25）**：
- 已验证：检验级四项合并 `grade_total`；末次插入的检验读数 `last_ins_test`；第一行的 slot 形式 `first_grade`，含 $E_2\approx1$ 与插入 $l\ge1$；顶层升次 `top_rise`，经 $d(h)$ 给界。
- 余下：方向能量（pr:dir-energy 三式）、人工阻尼、$\int\lVert Z_m\rVert$ 的具体界，以及总装。
- 方向能量进度（2026-12-25）：
  - 端点比较已完成：`end_weight_lower`/`end_weight_upper`、`end_lower_eta`/`end_upper_eta`。误差 $\eta$ 由 $\lVert Z\rVert\lVert\mathsf C_jZ\rVert+\lVert\mathsf C_jZ\rVert^2$ 控制。
  - eq:dir-sum 已有机器形式 `slab_sum_deriv`。
  - 逐级合成已完成 `hP`（`level_hP`）、`hK`（`level_hK`），面项一般付费 `face_pay_c`。
  - 逐级吸收骨架：`level_absorb_full`（实数形）、`level_weights`（权事实）、`sn_bounds`、`N_lower_pow`。
  - **对 $j$ 的一致性**（`WeakEstimate` 要求常数与 $k$ 无关，而 $j\le m_*(n)$ 随 $n$ 增长）：
    - 进入边际 $\xi jN$ 的项必须与 $j$ 无关。为此把输运的 $\delta$ 项保留为 $s\sum_hW_h(1)$（`tensor_absorbW` 修改），并把第一行的符号误差 $T^{-2}$ 按腿读取（`grPper_DT_leg`、`pair_leg_cs`、`first_line_leg`）。
    - 带 $C^j$ 的项只能乘 $n$-小量（$\kappa/n$、$\lVert\mathsf J_jZ\rVert$、$\varepsilon$、面项对摩擦 $n$），总装时用 $C^{m_*(n)}\ll n^{\delta}$。
  - 逐级与区间的骨架已完成：`level_energy`（六输入合成）、`dir_energy_slab`（板递推上 $\mathcal H'$ 的界）、`dir_interval_slab`（单区间，接 `dir_energy_uniform`/`dir_energy_tail`，取 $z_i=\lVert Z_i\rVert^2$、$c_2=\log(1+\xi)$）。
  - 六个输入的机器形式：hT `dir_transport_tenC`；hF `hF_leg`（`ret_weight_ten`+`gr_shift_leg`）；hS `level_hS`（`ret2_concrete`+`rise_weighted`）；hK `level_hK`+`corr_tensor`；hX `level_hX`+`symRD_norm`；hP `level_hP`。面项 $F$：`face_F`。
  - 余下：(i) 在具体板上一次代入，按纸面次序选参数：$h_b$ → $\delta_b$ → $\tau$ → $\delta$ → $T$、$\zeta$ → $R$ → $n$ 大。核对 `hsmall`（$\kappa/n\cdot j^2(7/4)^j4^j$ 由 `coarse_mStar_exp` 承担）。(ii) 源项、末次插入（gr-sum 第二式）、端点误差的 $\eta$ 具体界（粗因子）。代入时注意：hT、hF、hK 三处面项各用自己的面权 $w_\sigma$（`dir_transport_y`、`ret_weight_ten`、`corr_leg` 的 $\sigma$ 不同），各经 `dir_face_third` 得到深度权 $D_b$；$\lVert D_bx\rVert$ 随 $b$ 递减，取最小的 $b$ 统一成同一个 $F$。`hsmall` 已由 `hsmall_eventually` 处理。(iii) 罚项求和（`penalty_levels`，$7/5<2$）。(iv) 试探 $Z_{\rm pol}$ 的四个界，接 `weakAt_of_test`。

- **余项的去向（核对纸面 pr:dir-energy、le:dir-return、le:gr-sum 后，2026-12-25）**：
  - $\zeta$ 型误差（`ret2_concrete` 的 $\zeta\lVert Y_h\rVert^2$、$D(1+T)^{-1/6}\lVert Y_h\rVert^2$、$\eta c_W\lVert Y_h\rVert^2$ 等）与面带项，并入回返符号 $Q'=Q+\zeta'I+C'E_R$（`level_hS_shift`）。由严格符号吸收：边际降为 $\kappa\tau-\zeta-2b_0\zeta'$（`level_hPP_shift`），即纸面"$\zeta$ much smaller than $\xi_0$"。
  - 其余余项都是确定的 $n$-小量，即 $n^{-c}$ 乘粗因子，进入 $\eta(r)$：$E_{Kr}$、$E_X$、$\lVert Z\rVert\rho$、$2b_0E_{1r}$、$A_2F$、$D_{\rm face}F$。用到的粗界：
    - $\lVert Z_{i,l}\rVert\le$ `coarseB`（`rec_slab_coarse`、`coarse_coarseB`）；
    - $Z'$ 是以 $\chi'$ 为源的同一递推（`rec_slab_deriv`），故也有粗界；
    - `face_F` 的 $Q=\lVert Z'\rVert+|s|\lVert Z\rVert+|b_0|\lVert G\rVert$ 为粗因子，于是 $A_2F\lesssim\sqrt n\cdot(\text{粗}/n^2+\varepsilon^2b^2)$ 为 $n$-小。
  - 注意 $s_i\le e^{Ck^8}$ 本身是粗因子（纸面 $\eta_*$ 可乘 $s_m$、$e^{Ck^8}$）。
- **已修偏差（参数次序）**：冻结权比较的代价含 $T$。已用可积最大元的 Schur 检验修正：`retW_wdiff_entry`、`hb_line_entry`、`ret_weight_split`、`ret2_fullS`、`ret2_concreteS`、`hDe_boundary`。下游一律用 `ret2_concreteS`，取 $S_0=1+\tau(\mathrm{symA}+\delta_bX)$（$S_w-S_0=-\tau C_nH_b$ 为面形），$S_{00}=1+\tau\,\mathrm{symA}$，$S_0-S_{00}=\tau\delta_bX$。
- **第二式链已接通（2026-12-25）**：`ret2_concreteS` → `ret2_symbol`（`hE`：$\sum_hW_h(\zeta'I+C'E_{R_m})$）与 `level_hS`（`hS`）→ `level_hS_shift` → `level_hPP_shift`。$\zeta'$ 的各项按次序 $\tau\to T,\zeta,\theta,\eta\to R_2\to n$ 可小于 $\kappa\tau/(4b_0)$：
  - $T\lVert S_{00}-\sum\varphi_rP_r\rVert\le T\tau K(1/n+\varepsilon)$；
  - $T\cdot L/n$；
  - $K_3Te_1$（含 $\varepsilon(1+T)$ 与 $e^{TK-cR_2}$）；
  - $E=39m_0(a^2\sigma_1)^2\propto\tau|\delta_b|(\kappa_K+3)^{4R+8}$（$\delta_b$ 在 $h_b$ 之后取）；
  - 以及 $\zeta$、$D(1+T)^{-1/6}$、$\theta$、$\eta c_W$。
- **第二式的具体输入已备齐（2026-12-25）**：
  - 权的代数：`level_weights_alg`/`level_weights_face`；
  - 对称化冻结比较：`S00_frozen`（$\tau(K(1/n+\varepsilon)+|S|K_A/n)$）；
  - 换权假设：`hDe_slab`（$T\le n$，常数与 $T$ 无关）；
  - 符号形：`ret2_concreteSym`。
  - 范数取 $\sigma_1=3/2+\tau(C_nK_H+K_A+K(1+e_0)+|S|K_A)$：$\lVert S_s\rVert\le3/2$，$\lVert S_0\rVert\le3/2+\tau C_nK_H$，$\lVert S_{00}\rVert\le1+\tau K_A$，$\lVert\sum\varphi_rP_r\rVert\le\lVert S_{00}\rVert+\lVert S_{00}-\sum\rVert$。
  - 下一步把这些合成 `level_ret_slab`（板上一级的第二式），再与 `level_hS`、`rise_weighted` 接成 `level_full` 的 `hS`。
- **第二式的参数已选定（`ret2_small`，2026-12-25）**。代入时的次序：
  1. 先定 $\vartheta$（由 $\kappa$、$b_0$）和 $\sigma_b=5/2+K_A+K'$（取 $\tau\le1/(C_nK_H+1)$，使 $\tau C_nK_H\le1$，$K_c=1$，于是 $\sigma_b$ 与 $\delta_b$ 无关）；
  2. 再取 $\delta_b$ 小，使 $39m_0(a^2\sigma_b)^2\le\tau\vartheta$，其中 $m_0=\tau|\delta_b|(\kappa_K+3)^{4R+8}C_{\rm mix}$；
  3. 然后 $\tau\le\min(\tau_1(\delta_b),1/(C_nK_H+1))$；
  4. 最后取公共的 $T$：满足第一式的 $D_1(1+T)^{-1/6}$ 小与第二式的 $D(1+T)^{-1/6}\le\tau\vartheta/8$。它同时是插入 `grP` 近似的 $D_T$，并定下 $(H,a,\tau,z)$。再用 `ret2_slab` 取 $R,\dots,n$。
  5. 第一式的 Young 参数（`ret_weight_ten` 的 $\delta$）与输运的 $\delta$ 无关，在 $T,\zeta$ 之后取，使 $\tau K_1\delta\le\alpha_0(T,\zeta)$。它带来的面项 $C_1\tau K_1(1+1/\delta)$ 由摩擦 $n$ 吸收（`hfric`）。
- 下一步：一次代入的总定理，按 $h_b\to\delta_b\to\tau\to\delta\to T,\zeta\to R\to n$ 依次取常数，输出 `dir_energy_slab` 的 `hmain`。
- 第一行与末行（$i=0$ 的下降对 $-\chi b_0\,2!\langle h_0,E_0D_nC\rangle$）：`first_line_rec`、`first_line_ins`（已有），接到 `grades_sum` 的 $d_0$。
- 顶层：$s_m$ 与最后一次升次 `riseRd`（纸面 "the last uncancelled rise costs $Ck\exp(C(k+1)^5-k^8/2)$"），靠 $s_m\ge e^{k^8}$ 的阻尼。
- 人工阻尼 $-s_ij!\langle h,EZ_i\rangle$（纸面 dir-energy，"Summing the damping errors … uses $7/5<2$"）。
- 最后插入 $b_0\mathcal PZ_{i,P_*}$：gr-sum 第二式 $e^{-cP_*}$，需 gr-sum 的具体形式。
- gr-sum 第一式与 directional 能量界：$\sup_r\sum_ie^{c_2j_i}\lVert Z_i\rVert^2\le C\lVert F\rVert^2$，端点 $\le Ce^{-c_3k}\lVert F\rVert^2$。
- 对 $r$ 积分，接 `read_back` 与 `weakAt_of_test`，再沿序列得 `WeakEstimate ℓ`。
