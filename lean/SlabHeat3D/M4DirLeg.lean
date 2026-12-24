import SlabHeat3D.M4DirTensor

/-!
# M4: the one-leg transport inequality (directional.tex, le:dir-transport)

The assembly of `transport_decomp` with its five remainders and the tail and friction terms: for the
realization `A_a` at a symmetric root `U` with `U^2=K_H` and the homological correction `H`,
`n·2⟨B_1y,A_ay⟩+⟨y,D_BHy⟩` is the frozen periodic readout plus explicit error forms.
-/

namespace SlabHeat3D
open Finset Matrix EulerSum
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

theorem midK_neg (c : ℝ → ℝ) (f : ℤ → Face M → ℝ) : midK n c (fun d y => -f d y)=-midK n c f := by
  ext l l'; simp [midK]

/-- **The one-leg transport inequality** (le:dir-transport, one leg, before tensorization):
`n·2⟨B_1y,A_ay⟩+⟨y,D_BHy⟩` is at most the frozen periodic readout plus the tail, friction,
first-order, root-swap, readout, off-diagonal and generator-change error forms. -/
theorem transport_leg {ν ε : ℝ} (hν : 0<ν) (v : Field n M) {U U1 : Matrix I I ℝ} (hU : Uᵀ=U)
    (hK : U*U=hartreeMatrix ν 1 ε v)
    -- the symbol: kernels of normal range `R`, even/odd profiles, smooth position factors
    {R : ℕ} (hR : 2*(R+1)<n+1) {fE fO : ℤ → Face M → ℝ} (hfE : NRange R fE) (hfO : NRange R fO)
    (hsE : ∀ p x,fE (-p) (-x)=fE p x) (hsO : ∀ p x,fO (-p) (-x)=-fO p x)
    {B : ℝ} {cE cE1 cE2 cO cO1 cO2 : ℝ → ℝ}
    (hcE : ∀ x ∈ Set.Icc (0:ℝ) 1,HasDerivAt cE (cE1 x) x) (hcE1 : ∀ x ∈ Set.Icc (0:ℝ) 1,HasDerivAt cE1 (cE2 x) x)
    (hBE : ∀ x ∈ Set.Icc (0:ℝ) 1,|cE2 x| ≤ B)
    (hcO : ∀ x ∈ Set.Icc (0:ℝ) 1,HasDerivAt cO (cO1 x) x) (hcO1 : ∀ x ∈ Set.Icc (0:ℝ) 1,HasDerivAt cO1 (cO2 x) x)
    (hBO : ∀ x ∈ Set.Icc (0:ℝ) 1,|cO2 x| ≤ B)
    -- the midpoint kernels of the first-order term
    {L c0 F1 : ℝ}
    (gE : GoodMid (n:=n) L c0 (R+1) F1 (fun y => 1*cE1 y) (ndiff fE))
    (gO : GoodMid (n:=n) L c0 (R+1) F1 (fun y => 1*cO1 y) (ndiff fO))
    (wE : GoodWrap (n:=n) F1 (ndiff fE)) (wO : GoodWrap (n:=n) F1 (ndiff fO))
    -- the first-order remainder
    {Cr : ℝ}
    (hrE : ∀ l,∑ l',(abs (firstDif ν 1 ε v cE cE1 fE l l')) ≤ Cr) (hcE' : ∀ l',∑ l,(abs (firstDif ν 1 ε v cE cE1 fE l l')) ≤ Cr)
    (hrO : ∀ l,∑ l',(abs (firstDif ν 1 ε v cO cO1 fO l l')) ≤ Cr) (hcO' : ∀ l',∑ l,(abs (firstDif ν 1 ε v cO cO1 fO l l')) ≤ Cr)
    -- the bare periodic root
    {t s Q Qi : ℝ} (ht : 0<t) (hts : t ≤ s) (hQ : 0 ≤ Q) (hQi : 0 ≤ Qi)
    (hUt : ∀ i j,|bareRoot ν n M i j| ≤ Q*Real.exp (-t*torusSteps i j))
    (hUs : ∀ i j : I,|bareRoot ν n M i j| ≤ Q*Real.exp (-s*torusSteps i j))
    (hi : ∀ i j : I,|(bareRoot ν n M)⁻¹ i j| ≤ Qi*Real.exp (-t*torusSteps i j))
    {AU K1 KF : ℝ} (hAU : ∀ l,∑ u,(abs (bareRoot ν n M l u)) ≤ AU)
    (hK1 : ∀ u,∑ l,(fun _ => (1:ℝ)) l*(abs (bareRoot ν n M l u)) ≤ K1*(fun _ => (1:ℝ)) u)
    (hKF : ∀ u,∑ l,rhoF t (R+1) l*(abs (bareRoot ν n M l u)) ≤ KF*rhoF t (R+1) u)
    (h11 : 1 ≤ AU*K1) (h1F : 1 ≤ AU*KF)
    {AP KP : ℝ} (hAP : ∀ l,∑ u,(abs (perK (n:=n) (M:=M) (wrapP (ndiff fE)) l u)) ≤ AP)
    (hKP : ∀ u,∑ l,rho0 t l*(abs (perK (n:=n) (M:=M) (wrapP (ndiff fE)) l u)) ≤ KP*rho0 t u) (h1P : 1 ≤ AP*KP)
    -- the change of root
    {e Lf sf : ℝ} (hsf : 0<sf) (hLf : 0 ≤ Lf) (he : ‖U-U1‖ ≤ e)
    (hX : ∀ x y,|(U1-bareRoot ν n M) x y| ≤ Lf*Real.exp (-sf*faceDist x y))
    {AM K1M KρM : ℝ} (hAM : ∀ l,∑ u,(abs (midK n (fun y => 1*cE1 y) (ndiff fE) l u)) ≤ AM)
    (hK1M : ∀ u,∑ l,(fun _ => (1:ℝ)) l*(abs (midK n (fun y => 1*cE1 y) (ndiff fE) l u)) ≤ K1M*(fun _ => (1:ℝ)) u)
    (hKρM : ∀ u,∑ l,Real.exp (-sf*faceDepth l)*(abs (midK n (fun y => 1*cE1 y) (ndiff fE) l u)) ≤
      KρM*Real.exp (-sf*faceDepth u))
    (h1M : 1 ≤ AM*K1M) (h2M : 1 ≤ AM*KρM)
    -- the tail of the potential
    (cb : ℝ) (w : I → ℝ) (hw : ∀ l,0 ≤ w l) {Cv q F : ℝ} (hCv : 0 ≤ Cv) (hq0 : 0 ≤ q)
    (hv : ∀ l,|3*ε*(v l-cb)| ≤ Cv*w l)
    (hqE : ∀ l l',midK n cE fE l l' ≠ 0 → w l ≤ q*w l' ∧ w l' ≤ q*w l)
    (hFrE : ∀ l,∑ l',(abs (midK n cE fE l l')) ≤ F) (hFcE : ∀ l',∑ l,(abs (midK n cE fE l l')) ≤ F)
    (hqO : ∀ l l',midK n cO fO l l' ≠ 0 → w l ≤ q*w l' ∧ w l' ≤ q*w l)
    (hFrO : ∀ l,∑ l',(abs (midK n cO fO l l')) ≤ F) (hFcO : ∀ l',∑ l,(abs (midK n cO fO l l')) ≤ F)
    -- the friction
    {Af : ℝ}
    (hrP : ∀ l,∑ l',(abs (((1/2:ℝ) • (U*U*midK n cE fE+midK n cE fE*(U*U))) l l')) ≤ Af)
    (hcP : ∀ l',∑ l,(abs (((1/2:ℝ) • (U*U*midK n cE fE+midK n cE fE*(U*U))) l l')) ≤ Af)
    (hrOf : ∀ l,∑ l',(abs (midK n cO fO l l')) ≤ Af) (hcOf : ∀ l',∑ l,(abs (midK n cO fO l l')) ≤ Af)
    -- the precision of the generator change
    {δ : ℝ} (hδ : 0<δ) (y : J → ℝ) :
    let E := midK n cE fE
    let O := midK n cO fO
    let mE := midK n (fun y => 1*cE1 y) (ndiff fE)
    let mO := midK n (fun y => 1*cO1 y) (ndiff fO)
    let A := Dm (n:=n) (M:=M) ν*physM mE mO*Dm ν
    let H : Matrix J J ℝ := (1/4:ℝ) • ((A*rotS-rotS*A)*Wm ν)
    let Bg := (energyDriftMatrix U)ᵀ
    let σE : SlabGrid n M × Bool → ℂ := fun β => waveSign β.2*((fourier 1 (gridAngle β.1.1)).im/
      (bareFrequency ν (gridPoint 0 β.1):ℂ))*((bareFrequency ν (gridPoint 0 β.1):ℂ)^2*perHat (wrapP fE) β.1)
    let σO : SlabGrid n M × Bool → ℂ := fun β => waveSign β.2*((fourier 1 (gridAngle β.1.1)).im/
      (bareFrequency ν (gridPoint 0 β.1):ℂ))*(-(Complex.I*waveSign β.2*(bareFrequency ν (gridPoint 0 β.1):ℂ)*
        perHat (wrapP fO) β.1))
    let RD := (1/2:ℝ) • (posJ (fun y => 1*cE1 y)*polMat σE+polMat σE*posJ (fun y => 1*cE1 y))+
      (1/2:ℝ) • (posJ (fun y => 1*cO1 y)*polMat σO+polMat σO*posJ (fun y => 1*cO1 y))
    (n:ℝ)*(2*((Bg *ᵥ y) ⬝ᵥ (realMat U E O *ᵥ y)))+bil (Bgᵀ*H+H*Bg) y y ≤ bil RD y y+
      -- tail
      3*((1+q)/2*((n:ℝ)*Cv*F))*wsum w (dmv U y)+
      -- friction
      (n:ℝ)*(6*Af)*wsum (bandW (R+1)) (dmv U y)+
      -- first-order expansion
      ((3/2)*(1*B/(2*n)*F1)*wsum (fun _ => 1) (dmv U y)+(3/2)*Cr*wsum (bandW (R+1)) (dmv U y))+
      -- change of root
      (e*(AM*K1M)/2*wsum (fun _ => 1) y+Lf*faceC sf*(AM*KρM)/2*wsum (fun x => Real.exp (-sf*faceDepth x)) y)+
      -- readout
      ((3/2)*(L*((R+1:ℕ):ℝ)/(2*n)*F1*(AU*K1)*wsum (fun _ => 1) y+c0*F1*(AU*KF)*wsum (rhoF t (R+1)) y)+
        (1/4)*(L/n*(Q*(2*(1+1/(t/2)))^3))*(AP*KP)*wsum (rho0 t) y)+
      -- off-diagonal removal
      offBd t s Qi Q L c0 (2*F1) (R+1) y+
      -- generator change
      ‖H‖*(δ*wsum (fun _ => 1) y+δ⁻¹*(4*e^2*wsum (fun _ => 1) y+
        (4*(Lf*faceC sf)^2+8)*wsum (fun x => Real.exp (-sf*faceDepth x)) y)) := by
  intro E O mE mO A H Bg σE σO RD
  have hp := bare_root_symm (n:=n) (M:=M) hν
  have hE : Eᵀ=E := midK_transpose hsE
  have hO : Oᵀ=-O := by
    simp only [O]; rw [midK_transpose_gen,← midK_neg]
    congr 1; funext d x; simp only [reflP]; exact hsO d x
  have hd := transport_decomp (ν:=ν) hU hE hO hp mE mO (tailM ε v E) (tailM ε v O) H RD y
  simp only at hd
  rw [hd]
  -- the pieces
  have p1 := tail_phys ε v cb w hw hCv hq0 hv E O hqE hFrE hFcE hqO hFrO hFcO (dmv U y)
  have nP : NFar (R+1) ((1/2:ℝ) • (U*U*E+E*(U*U))) := by
    rw [hK]
    refine nfar_smul (nfar_add ?_ ?_) _
    · have := nfar_mul (nfar_hartree ν 1 ε v) (nfar_midK hfE cE); rwa [add_comm] at this
    · exact nfar_mul (nfar_midK hfE cE) (nfar_hartree ν 1 ε v)
  have p2 := friction_terms (U:=U) nP (nfar_mono (Nat.le_succ R) (nfar_midK hfO cO)) hrP hcP hrOf hcOf y
  have gE' := gE.2.2.2.1; have gE'' := gE.2.2.2.2; have gO' := gO.2.2.2.1; have gO'' := gO.2.2.2.2
  have p3 := expand_form ν 1 ε zero_le_one v (R:=R) hfE hfO hcE hcE1 hBE hcO hcO1 hBO
    (fun l => gE' l) (fun l' => gE'' l') (fun l => gO' l) (fun l' => gO'' l') hrE hcE' hrO hcO' (dmv U y)
  simp only at p3
  rw [← hK] at p3
  have p4 := root_swap_bound U U1 (bareRoot ν n M) mE hsf hLf he hX hAM hK1M hKρM h1M h2M y
  have p5 := read_leg hν hR hfE hfO hsE hsO (gm_L gE) ht gE gO wE wO hQ hUt hAU hK1 hKF h11 h1F hAP hKP h1P y
  simp only at p5
  have p6 := offdiag_leg hν hQi hQ ht hts hi hUs (by omega) gE gO y
  simp only at p6
  have p7 := pert_face H U U1 (bareRoot ν n M) hsf hLf he hX hδ y
  simp only at p7
  have hRD : bil RD y y=bil ((1/2:ℝ) • (posJ (fun y => 1*cE1 y)*polMat σE+polMat σE*posJ (fun y => 1*cE1 y))) y y+
      bil ((1/2:ℝ) • (posJ (fun y => 1*cO1 y)*polMat σO+polMat σO*posJ (fun y => 1*cO1 y))) y y := bil_add _ _ _ _
  have a1 := (le_abs_self _).trans p1
  have a2 := (neg_abs_le _).trans' (neg_le_neg p2)
  have a3 := (le_abs_self _).trans p3
  have a4 := (le_abs_self _).trans p4
  have a5 := (le_abs_self _).trans p5
  have a6 := (le_abs_self _).trans p6
  have a7 := (le_abs_self _).trans p7
  rw [hRD]
  simp only [E,O,mE,mO,A,H,physM] at a1 a2 a3 a4 a5 a6 a7 ⊢
  linarith

theorem ind_sum_le {X : Type*} [Fintype X] (c : X → Fin (n+1)) (hc : Function.Injective c) (a : Fin (n+1)) :
    ∑ j : X,(if c j=a then (1:ℝ) else 0) ≤ 1 := by
  rw [sum_boole]
  have : (univ.filter fun j => c j=a).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    simp only [mem_filter] at hx hy
    exact hc (hx.2.trans hy.2.symm)
  exact_mod_cast this

/-- **The row sums of the Hartree matrix**: `\sum_u|K_H(l,u)|≤|ν^2+3εv_l|+12g`. -/
theorem hartree_row (ν g ε : ℝ) (hg : 0 ≤ g) (v : Field n M) (l : I) :
    ∑ u,(abs (hartreeMatrix ν g ε v l u)) ≤ (abs (ν^2+3*ε*v l))+12*g := by
  set K := hartreeMatrix ν g ε v
  set p : Field n M := fun u => if 0 ≤ K l u then 1 else -1
  have hp : ∀ u,|p u| ≤ 1 := fun u => by simp only [p]; split_ifs <;> simp
  have e : ∑ u,(abs (K l u))=(K *ᵥ p) l := by
    simp only [mulVec,dotProduct,p]
    refine sum_congr rfl fun u _ => ?_
    split_ifs with h
    · rw [abs_of_nonneg h,mul_one]
    · rw [abs_of_neg (lt_of_not_ge h)]; ring
  rw [e]
  obtain ⟨a,x⟩ := l
  rw [hartree_apply]
  have d : ∀ u w,|p u-p w| ≤ 2 := fun u w => (abs_sub _ _).trans (by linarith [hp u,hp w])
  have hN : |∑ j : Fin n,((if j.succ=a then (1:ℝ) else 0)-(if j.castSucc=a then 1 else 0))*(p (j.succ,x)-p (j.castSucc,x))| ≤ 4 := by
    calc _ ≤ ∑ j : Fin n,((if j.succ=a then (1:ℝ) else 0)+(if j.castSucc=a then 1 else 0))*2 := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
          rw [abs_mul]
          have h1 : |(if j.succ=a then (1:ℝ) else 0)-(if j.castSucc=a then 1 else 0)| ≤
              (if j.succ=a then (1:ℝ) else 0)+(if j.castSucc=a then 1 else 0) := by
            split_ifs <;> norm_num
          have h2 := d (j.succ,x) (j.castSucc,x)
          have h3 : 0 ≤ (if j.succ=a then (1:ℝ) else 0)+(if j.castSucc=a then 1 else 0) := by
            split_ifs <;> norm_num
          nlinarith [abs_nonneg ((if j.succ=a then (1:ℝ) else 0)-(if j.castSucc=a then 1 else 0)),
            abs_nonneg (p (j.succ,x)-p (j.castSucc,x))]
      _=2*(∑ j : Fin n,(if j.succ=a then (1:ℝ) else 0)+∑ j : Fin n,(if j.castSucc=a then (1:ℝ) else 0)) := by
          rw [← sum_add_distrib,mul_sum]; exact sum_congr rfl fun _ _ => by ring
      _ ≤ 2*(1+1) := by
          gcongr
          · exact ind_sum_le (fun j : Fin n => j.succ) (Fin.succ_injective _) a
          · exact ind_sum_le (fun j : Fin n => j.castSucc) (Fin.castSucc_injective n) a
      _=4 := by norm_num
  have hY : |(p (a,x)-p (a,(x.1-1,x.2)))-(p (a,(x.1+1,x.2))-p (a,x))| ≤ 4 :=
    (abs_sub _ _).trans (by linarith [d (a,x) (a,(x.1-1,x.2)),d (a,(x.1+1,x.2)) (a,x)])
  have hZ : |(p (a,x)-p (a,(x.1,x.2-1)))-(p (a,(x.1,x.2+1))-p (a,x))| ≤ 4 :=
    (abs_sub _ _).trans (by linarith [d (a,x) (a,(x.1,x.2-1)),d (a,(x.1,x.2+1)) (a,x)])
  have h0 : |(ν^2+3*ε*v (a,x))*p (a,x)| ≤ |ν^2+3*ε*v (a,x)| := by
    rw [abs_mul]; have := hp (a,x); have := abs_nonneg (ν^2+3*ε*v (a,x)); nlinarith
  have hs := abs_add_le (∑ j : Fin n,((if j.succ=a then (1:ℝ) else 0)-(if j.castSucc=a then 1 else 0))*(p (j.succ,x)-p (j.castSucc,x)))
    ((p (a,x)-p (a,(x.1-1,x.2)))-(p (a,(x.1+1,x.2))-p (a,x)))
  have hs2 := abs_add_le (∑ j : Fin n,((if j.succ=a then (1:ℝ) else 0)-(if j.castSucc=a then 1 else 0))*(p (j.succ,x)-p (j.castSucc,x))+
    ((p (a,x)-p (a,(x.1-1,x.2)))-(p (a,(x.1+1,x.2))-p (a,x))))
    ((p (a,x)-p (a,(x.1,x.2-1)))-(p (a,(x.1,x.2+1))-p (a,x)))
  refine (le_abs_self _).trans ((abs_add_le _ _).trans ?_)
  rw [abs_mul g,abs_of_nonneg hg]
  have := abs_nonneg (∑ j : Fin n,((if j.succ=a then (1:ℝ) else 0)-(if j.castSucc=a then 1 else 0))*(p (j.succ,x)-p (j.castSucc,x))+
    ((p (a,x)-p (a,(x.1-1,x.2)))-(p (a,(x.1+1,x.2))-p (a,x)))+
    ((p (a,x)-p (a,(x.1,x.2-1)))-(p (a,(x.1,x.2+1))-p (a,x))))
  nlinarith

theorem row_mul (X Y : Matrix I I ℝ) {a b : ℝ} (hX : ∀ l,∑ u,(abs (X l u)) ≤ a) (hY : ∀ u,∑ w,(abs (Y u w)) ≤ b)
    (l : I) : ∑ w,(abs ((X*Y) l w)) ≤ a*b := by
  have hb : 0 ≤ b := (sum_nonneg fun _ _ => abs_nonneg _).trans (hY l)
  calc ∑ w,(abs ((X*Y) l w)) ≤ ∑ w,∑ u,(abs (X l u))*(abs (Y u w)) := sum_le_sum fun w _ => by
        rw [mul_apply]; exact (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun u _ => abs_mul _ _))
    _=∑ u,(abs (X l u))*∑ w,(abs (Y u w)) := by rw [sum_comm]; simp only [mul_sum]
    _ ≤ ∑ u,(abs (X l u))*b := sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hY u) (abs_nonneg _)
    _ ≤ a*b := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hX l) hb

theorem col_mul (X Y : Matrix I I ℝ) {a b : ℝ} (hX : ∀ u,∑ l,(abs (X l u)) ≤ a) (hY : ∀ w,∑ u,(abs (Y u w)) ≤ b)
    (w : I) : ∑ l,(abs ((X*Y) l w)) ≤ a*b := by
  have ha : 0 ≤ a := (sum_nonneg fun _ _ => abs_nonneg _).trans (hX w)
  calc ∑ l,(abs ((X*Y) l w)) ≤ ∑ l,∑ u,(abs (X l u))*(abs (Y u w)) := sum_le_sum fun l _ => by
        rw [mul_apply]; exact (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun u _ => abs_mul _ _))
    _=∑ u,(∑ l,(abs (X l u)))*(abs (Y u w)) := by rw [sum_comm]; simp only [sum_mul]
    _ ≤ ∑ u,a*(abs (Y u w)) := sum_le_sum fun u _ => mul_le_mul_of_nonneg_right (hX u) (abs_nonneg _)
    _ ≤ a*b := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (hY w) ha

/-- **The row and column sums of the first-order remainder** are `O(n)`. -/
theorem firstDif_row (ν g ε : ℝ) (v : Field n M) (c c1 : ℝ → ℝ) (f : ℤ → Face M → ℝ) {AK F F' V : ℝ}
    (hKr : ∀ l,∑ u,(abs (hartreeMatrix ν g ε v l u)) ≤ AK) (hKc : ∀ u,∑ l,(abs (hartreeMatrix ν g ε v l u)) ≤ AK)
    (hEr : ∀ l,∑ u,(abs (midK n c f l u)) ≤ F) (hEc : ∀ u,∑ l,(abs (midK n c f l u)) ≤ F)
    (hv : ∀ l,|v l| ≤ V)
    (hMr : ∀ l,∑ u,(abs (midK n (fun y => g*c1 y) (ndiff f) l u)) ≤ F')
    (hMc : ∀ u,∑ l,(abs (midK n (fun y => g*c1 y) (ndiff f) l u)) ≤ F') :
    (∀ l,∑ l',(abs (firstDif ν g ε v c c1 f l l')) ≤ (n:ℝ)*(2*(AK*F)+6*(abs ε)*V*F)+F') ∧
      (∀ l',∑ l,(abs (firstDif ν g ε v c c1 f l l')) ≤ (n:ℝ)*(2*(AK*F)+6*(abs ε)*V*F)+F') := by
  have pt : ∀ l l',(abs (firstDif ν g ε v c c1 f l l')) ≤
      (n:ℝ)*((abs ((hartreeMatrix ν g ε v*midK n c f) l l'))+(abs ((midK n c f*hartreeMatrix ν g ε v) l l'))+
        6*(abs ε)*V*(abs (midK n c f l l')))+(abs (midK n (fun y => g*c1 y) (ndiff f) l l')) := by
    intro l l'
    simp only [firstDif,sub_apply]
    have h1 : |3*ε*(v l-v l')*midK n c f l l'| ≤ 6*(abs ε)*V*(abs (midK n c f l l')) := by
      rw [abs_mul,abs_mul,abs_mul]
      have := (abs_sub _ _).trans (add_le_add (hv l) (hv l'))
      have := abs_nonneg (midK n c f l l'); have := abs_nonneg ε
      have h3 : |(3:ℝ)|=3 := by norm_num
      rw [h3]
      have h4 : 3*(abs ε)*(abs (v l-v l')) ≤ 3*(abs ε)*(V+V) := by gcongr
      nlinarith
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
    calc _ ≤ (abs ((n:ℝ)*((hartreeMatrix ν g ε v*midK n c f) l l'-(midK n c f*hartreeMatrix ν g ε v) l l'-
          3*ε*(v l-v l')*midK n c f l l')))+(abs (midK n (fun y => g*c1 y) (ndiff f) l l')) := abs_sub _ _
      _ ≤ _ := by
          rw [abs_mul,Nat.abs_cast]
          gcongr
          refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _)) h1)
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
  constructor
  · intro l
    calc _ ≤ ∑ l',((n:ℝ)*((abs ((hartreeMatrix ν g ε v*midK n c f) l l'))+(abs ((midK n c f*hartreeMatrix ν g ε v) l l'))+
          6*(abs ε)*V*(abs (midK n c f l l')))+(abs (midK n (fun y => g*c1 y) (ndiff f) l l'))) := sum_le_sum fun l' _ => pt l l'
      _=(n:ℝ)*(∑ l',(abs ((hartreeMatrix ν g ε v*midK n c f) l l'))+∑ l',(abs ((midK n c f*hartreeMatrix ν g ε v) l l'))+
          6*(abs ε)*V*∑ l',(abs (midK n c f l l')))+∑ l',(abs (midK n (fun y => g*c1 y) (ndiff f) l l')) := by
          rw [sum_add_distrib,← mul_sum,sum_add_distrib,sum_add_distrib,← mul_sum]
      _ ≤ (n:ℝ)*(AK*F+F*AK+6*(abs ε)*V*F)+F' := by
          have hV : 0 ≤ V := (abs_nonneg _).trans (hv l)
          gcongr
          · exact row_mul _ _ hKr hEr l
          · exact row_mul _ _ hEr hKr l
          · exact hEr l
          · exact hMr l
      _=_ := by ring
  · intro l'
    calc _ ≤ ∑ l,((n:ℝ)*((abs ((hartreeMatrix ν g ε v*midK n c f) l l'))+(abs ((midK n c f*hartreeMatrix ν g ε v) l l'))+
          6*(abs ε)*V*(abs (midK n c f l l')))+(abs (midK n (fun y => g*c1 y) (ndiff f) l l'))) := sum_le_sum fun l _ => pt l l'
      _=(n:ℝ)*(∑ l,(abs ((hartreeMatrix ν g ε v*midK n c f) l l'))+∑ l,(abs ((midK n c f*hartreeMatrix ν g ε v) l l'))+
          6*(abs ε)*V*∑ l,(abs (midK n c f l l')))+∑ l,(abs (midK n (fun y => g*c1 y) (ndiff f) l l')) := by
          rw [sum_add_distrib,← mul_sum,sum_add_distrib,sum_add_distrib,← mul_sum]
      _ ≤ (n:ℝ)*(AK*F+F*AK+6*(abs ε)*V*F)+F' := by
          have hV : 0 ≤ V := (abs_nonneg _).trans (hv l')
          gcongr
          · exact col_mul _ _ hKc hEc l'
          · exact col_mul _ _ hEc hKc l'
          · exact hEc l'
          · exact hMc l'
      _=_ := by ring

/-- Row and column sums of a midpoint kernel: `≤c_0F_1`. -/
theorem midK_sums {L c0 F1 : ℝ} {R : ℕ} {c : ℝ → ℝ} {f : ℤ → Face M → ℝ} (g : GoodMid (n:=n) L c0 R F1 c f) :
    (∀ l,∑ u,(abs (midK n c f l u)) ≤ c0*F1) ∧ (∀ u,∑ l,(abs (midK n c f l u)) ≤ c0*F1) := by
  have hc0 := gm_c0 g
  have pt : ∀ l u : I,(abs (midK n c f l u)) ≤ c0*(abs (f ((l.1:ℕ)-(u.1:ℕ):ℤ) (l.2-u.2))) := by
    intro l u; simp only [midK]; rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (g.2.1 _) (abs_nonneg _)
  constructor
  · intro l
    calc _ ≤ ∑ u,c0*(abs (f ((l.1:ℕ)-(u.1:ℕ):ℤ) (l.2-u.2))) := sum_le_sum fun u _ => pt l u
      _ ≤ c0*F1 := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (g.2.2.2.1 l) hc0
  · intro u
    calc _ ≤ ∑ l,c0*(abs (f ((l.1:ℕ)-(u.1:ℕ):ℤ) (l.2-u.2))) := sum_le_sum fun l _ => pt l u
      _ ≤ c0*F1 := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (g.2.2.2.2 u) hc0

/-- The diagonal weight matrix of `wsum ρ`. -/
def wdiag (ρ : I → ℝ) : Matrix J J ℝ := diagonal (Sum.elim ρ ρ)

theorem wsum_bil (ρ : I → ℝ) (y : J → ℝ) : wsum ρ y=bil (wdiag ρ) y y := by
  simp only [wsum,bil,wdiag,diagonal_apply,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,mul_ite,mul_zero,
    ite_mul,zero_mul,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,if_false,sum_const_zero,add_zero,zero_add,
    sum_ite_eq,mem_univ,if_true]
  congr 1 <;> exact sum_congr rfl fun _ _ => by ring

/-- The energy-coordinate map `y\mapsto(Um,p)`. -/
def dmM (U : Matrix I I ℝ) : Matrix J J ℝ := fromBlocks U 0 0 1

theorem dmv_eq (U : Matrix I I ℝ) (y : J → ℝ) : dmv U y=dmM U *ᵥ y := rfl

theorem bil_conj {X : Type*} [Fintype X] (P D : Matrix X X ℝ) (y : X → ℝ) :
    bil (Pᵀ*D*P) y y=bil D (P *ᵥ y) (P *ᵥ y) := by
  rw [bil_dot,bil_dot,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]

/-- A weight on the energy coordinates as a matrix. -/
def dWE (U : Matrix I I ℝ) (ρ : I → ℝ) : Matrix J J ℝ := (dmM U)ᵀ*wdiag ρ*dmM U

theorem wsum_dW (U : Matrix I I ℝ) (ρ : I → ℝ) (y : J → ℝ) : wsum ρ (dmv U y)=bil (dWE U ρ) y y := by
  rw [dWE,bil_conj,wsum_bil,dmv_eq]

/-- The derivative of a symmetric form along `B`: `2⟨By,Ay⟩=⟨y,(B^TA+AB)y⟩`. -/
theorem drv_bil {X : Type*} [Fintype X] (B A : Matrix X X ℝ) (hA : Aᵀ=A) (y : X → ℝ) :
    2*((B *ᵥ y) ⬝ᵥ (A *ᵥ y))=bil (Bᵀ*A+A*B) y y := by
  rw [bil_add,bil_dot,bil_dot,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec y Bᵀ,vecMul_transpose,
    dotProduct_mulVec y A,← hA,vecMul_transpose,hA,dotProduct_comm (A *ᵥ y)]
  ring

theorem transport_leg_mat {ν ε : ℝ} (hν : 0<ν) (v : Field n M) {U U1 : Matrix I I ℝ} (hU : Uᵀ=U)
    (hK : U*U=hartreeMatrix ν 1 ε v)
    -- the symbol: kernels of normal range `R`, even/odd profiles, smooth position factors
    {R : ℕ} (hR : 2*(R+1)<n+1) {fE fO : ℤ → Face M → ℝ} (hfE : NRange R fE) (hfO : NRange R fO)
    (hsE : ∀ p x,fE (-p) (-x)=fE p x) (hsO : ∀ p x,fO (-p) (-x)=-fO p x)
    {B : ℝ} {cE cE1 cE2 cO cO1 cO2 : ℝ → ℝ}
    (hcE : ∀ x ∈ Set.Icc (0:ℝ) 1,HasDerivAt cE (cE1 x) x) (hcE1 : ∀ x ∈ Set.Icc (0:ℝ) 1,HasDerivAt cE1 (cE2 x) x)
    (hBE : ∀ x ∈ Set.Icc (0:ℝ) 1,|cE2 x| ≤ B)
    (hcO : ∀ x ∈ Set.Icc (0:ℝ) 1,HasDerivAt cO (cO1 x) x) (hcO1 : ∀ x ∈ Set.Icc (0:ℝ) 1,HasDerivAt cO1 (cO2 x) x)
    (hBO : ∀ x ∈ Set.Icc (0:ℝ) 1,|cO2 x| ≤ B)
    -- the midpoint kernels of the first-order term
    {L c0 F1 : ℝ}
    (gE : GoodMid (n:=n) L c0 (R+1) F1 (fun y => 1*cE1 y) (ndiff fE))
    (gO : GoodMid (n:=n) L c0 (R+1) F1 (fun y => 1*cO1 y) (ndiff fO))
    (wE : GoodWrap (n:=n) F1 (ndiff fE)) (wO : GoodWrap (n:=n) F1 (ndiff fO))
    -- the first-order remainder
    {Cr : ℝ}
    (hrE : ∀ l,∑ l',(abs (firstDif ν 1 ε v cE cE1 fE l l')) ≤ Cr) (hcE' : ∀ l',∑ l,(abs (firstDif ν 1 ε v cE cE1 fE l l')) ≤ Cr)
    (hrO : ∀ l,∑ l',(abs (firstDif ν 1 ε v cO cO1 fO l l')) ≤ Cr) (hcO' : ∀ l',∑ l,(abs (firstDif ν 1 ε v cO cO1 fO l l')) ≤ Cr)
    -- the bare periodic root
    {t s Q Qi : ℝ} (ht : 0<t) (hts : t ≤ s) (hQ : 0 ≤ Q) (hQi : 0 ≤ Qi)
    (hUt : ∀ i j,|bareRoot ν n M i j| ≤ Q*Real.exp (-t*torusSteps i j))
    (hUs : ∀ i j : I,|bareRoot ν n M i j| ≤ Q*Real.exp (-s*torusSteps i j))
    (hi : ∀ i j : I,|(bareRoot ν n M)⁻¹ i j| ≤ Qi*Real.exp (-t*torusSteps i j))
    {AU K1 KF : ℝ} (hAU : ∀ l,∑ u,(abs (bareRoot ν n M l u)) ≤ AU)
    (hK1 : ∀ u,∑ l,(fun _ => (1:ℝ)) l*(abs (bareRoot ν n M l u)) ≤ K1*(fun _ => (1:ℝ)) u)
    (hKF : ∀ u,∑ l,rhoF t (R+1) l*(abs (bareRoot ν n M l u)) ≤ KF*rhoF t (R+1) u)
    (h11 : 1 ≤ AU*K1) (h1F : 1 ≤ AU*KF)
    {AP KP : ℝ} (hAP : ∀ l,∑ u,(abs (perK (n:=n) (M:=M) (wrapP (ndiff fE)) l u)) ≤ AP)
    (hKP : ∀ u,∑ l,rho0 t l*(abs (perK (n:=n) (M:=M) (wrapP (ndiff fE)) l u)) ≤ KP*rho0 t u) (h1P : 1 ≤ AP*KP)
    -- the change of root
    {e Lf sf : ℝ} (hsf : 0<sf) (hLf : 0 ≤ Lf) (he : ‖U-U1‖ ≤ e)
    (hX : ∀ x y,|(U1-bareRoot ν n M) x y| ≤ Lf*Real.exp (-sf*faceDist x y))
    {AM K1M KρM : ℝ} (hAM : ∀ l,∑ u,(abs (midK n (fun y => 1*cE1 y) (ndiff fE) l u)) ≤ AM)
    (hK1M : ∀ u,∑ l,(fun _ => (1:ℝ)) l*(abs (midK n (fun y => 1*cE1 y) (ndiff fE) l u)) ≤ K1M*(fun _ => (1:ℝ)) u)
    (hKρM : ∀ u,∑ l,Real.exp (-sf*faceDepth l)*(abs (midK n (fun y => 1*cE1 y) (ndiff fE) l u)) ≤
      KρM*Real.exp (-sf*faceDepth u))
    (h1M : 1 ≤ AM*K1M) (h2M : 1 ≤ AM*KρM)
    -- the tail of the potential
    (cb : ℝ) (w : I → ℝ) (hw : ∀ l,0 ≤ w l) {Cv q F : ℝ} (hCv : 0 ≤ Cv) (hq0 : 0 ≤ q)
    (hv : ∀ l,|3*ε*(v l-cb)| ≤ Cv*w l)
    (hqE : ∀ l l',midK n cE fE l l' ≠ 0 → w l ≤ q*w l' ∧ w l' ≤ q*w l)
    (hFrE : ∀ l,∑ l',(abs (midK n cE fE l l')) ≤ F) (hFcE : ∀ l',∑ l,(abs (midK n cE fE l l')) ≤ F)
    (hqO : ∀ l l',midK n cO fO l l' ≠ 0 → w l ≤ q*w l' ∧ w l' ≤ q*w l)
    (hFrO : ∀ l,∑ l',(abs (midK n cO fO l l')) ≤ F) (hFcO : ∀ l',∑ l,(abs (midK n cO fO l l')) ≤ F)
    -- the friction
    {Af : ℝ}
    (hrP : ∀ l,∑ l',(abs (((1/2:ℝ) • (U*U*midK n cE fE+midK n cE fE*(U*U))) l l')) ≤ Af)
    (hcP : ∀ l',∑ l,(abs (((1/2:ℝ) • (U*U*midK n cE fE+midK n cE fE*(U*U))) l l')) ≤ Af)
    (hrOf : ∀ l,∑ l',(abs (midK n cO fO l l')) ≤ Af) (hcOf : ∀ l',∑ l,(abs (midK n cO fO l l')) ≤ Af)
    -- the precision of the generator change
    {δ : ℝ} (hδ : 0<δ) :
    let E := midK n cE fE
    let O := midK n cO fO
    let mE := midK n (fun y => 1*cE1 y) (ndiff fE)
    let mO := midK n (fun y => 1*cO1 y) (ndiff fO)
    let A := Dm (n:=n) (M:=M) ν*physM mE mO*Dm ν
    let H : Matrix J J ℝ := (1/4:ℝ) • ((A*rotS-rotS*A)*Wm ν)
    let Bg := (energyDriftMatrix U)ᵀ
    let σE : SlabGrid n M × Bool → ℂ := fun β => waveSign β.2*((fourier 1 (gridAngle β.1.1)).im/
      (bareFrequency ν (gridPoint 0 β.1):ℂ))*((bareFrequency ν (gridPoint 0 β.1):ℂ)^2*perHat (wrapP fE) β.1)
    let σO : SlabGrid n M × Bool → ℂ := fun β => waveSign β.2*((fourier 1 (gridAngle β.1.1)).im/
      (bareFrequency ν (gridPoint 0 β.1):ℂ))*(-(Complex.I*waveSign β.2*(bareFrequency ν (gridPoint 0 β.1):ℂ)*
        perHat (wrapP fO) β.1))
    let RD := (1/2:ℝ) • (posJ (fun y => 1*cE1 y)*polMat σE+polMat σE*posJ (fun y => 1*cE1 y))+
      (1/2:ℝ) • (posJ (fun y => 1*cO1 y)*polMat σO+polMat σO*posJ (fun y => 1*cO1 y))
    let aq := Qi*(2*(1+1/(t/2)))^3
    let uq := Q*(2*(1+1/(s/2)))^3*(Q*(2*(1+1/(s-t/2)))^3)
    let X : Matrix J J ℝ := (n:ℝ) • (Bgᵀ*realMat U E O+realMat U E O*Bg)+(Bgᵀ*H+H*Bg)
    let Y : Matrix J J ℝ := RD+(3*((1+q)/2*((n:ℝ)*Cv*F))) • dWE U w+((n:ℝ)*(6*Af)) • dWE U (bandW (R+1))+
      ((3/2)*(1*B/(2*n)*F1)) • dWE U (fun _ => 1)+((3/2)*Cr) • dWE U (bandW (R+1))+
      (e*(AM*K1M)/2) • wdiag (fun _ => 1)+(Lf*faceC sf*(AM*KρM)/2) • wdiag (fun x => Real.exp (-sf*faceDepth x))+
      ((3/2)*(L*((R+1:ℕ):ℝ)/(2*n)*F1*(AU*K1))) • wdiag (fun _ => 1)+((3/2)*(c0*F1*(AU*KF))) • wdiag (rhoF t (R+1))+
      ((1/4)*(L/n*(Q*(2*(1+1/(t/2)))^3))*(AP*KP)) • wdiag (rho0 t)+
      (L/(2*n)*((2*F1)*aq)*((uq+1)*(uq+1))) • wdiag (rhoR t (R+1))+
      (c0*((2*F1)*aq)*(2*((uq+1)*(uq+1)))) • wdiag (rhoF t (R+1))+
      (‖H‖*δ+‖H‖*(δ⁻¹*(4*e^2))) • wdiag (fun _ => 1)+
      (‖H‖*(δ⁻¹*(4*(Lf*faceC sf)^2+8))) • wdiag (fun x => Real.exp (-sf*faceDepth x))
    ∀ y : J → ℝ,bil X y y ≤ bil Y y y := by
  intro E O mE mO A H Bg σE σO RD aq uq X Y y
  have hp := bare_root_symm (n:=n) (M:=M) hν
  have hE : Eᵀ=E := midK_transpose hsE
  have hO : Oᵀ=-O := by
    simp only [O]; rw [midK_transpose_gen,← midK_neg]
    congr 1; funext d x; simp only [reflP]; exact hsO d x
  have h := transport_leg hν v hU hK hR hfE hfO hsE hsO hcE hcE1 hBE hcO hcO1 hBO gE gO wE wO hrE hcE' hrO hcO' ht hts hQ hQi hUt hUs hi hAU hK1 hKF h11 h1F hAP hKP h1P hsf hLf he hX hAM hK1M hKρM h1M h2M cb w hw hCv hq0 hv hqE hFrE hFcE hqO hFrO hFcO hrP hcP hrOf hcOf hδ y
  simp only at h
  have hX : bil X y y=(n:ℝ)*(2*((Bg *ᵥ y) ⬝ᵥ (realMat U E O *ᵥ y)))+bil (Bgᵀ*H+H*Bg) y y := by
    simp only [X]; rw [bil_add,bil_smul,drv_bil _ _ (realMat_transpose hU hE hO)]
  have hoff : offBd t s Qi Q L c0 (2*F1) (R+1) y=
      (L/(2*n)*((2*F1)*aq)*((uq+1)*(uq+1)))*wsum (rhoR t (R+1)) y+
      (c0*((2*F1)*aq)*(2*((uq+1)*(uq+1))))*wsum (rhoF t (R+1)) y := by
    dsimp only [aq,uq]; unfold offBd
    generalize wsum (rhoR t (R+1)) y=WR
    generalize wsum (rhoF t (R+1)) y=WF
    generalize Qi*(2*(1+1/(t/2)))^3=a0
    generalize Q*(2*(1+1/(s/2)))^3*(Q*(2*(1+1/(s-t/2)))^3)=u0
    ring
  have hY : bil Y y y=bil RD y y+3*((1+q)/2*((n:ℝ)*Cv*F))*wsum w (dmv U y)+
      (n:ℝ)*(6*Af)*wsum (bandW (R+1)) (dmv U y)+
      ((3/2)*(1*B/(2*n)*F1)*wsum (fun _ => 1) (dmv U y)+(3/2)*Cr*wsum (bandW (R+1)) (dmv U y))+
      (e*(AM*K1M)/2*wsum (fun _ => 1) y+Lf*faceC sf*(AM*KρM)/2*wsum (fun x => Real.exp (-sf*faceDepth x)) y)+
      ((3/2)*(L*((R+1:ℕ):ℝ)/(2*n)*F1*(AU*K1)*wsum (fun _ => 1) y+c0*F1*(AU*KF)*wsum (rhoF t (R+1)) y)+
        (1/4)*(L/n*(Q*(2*(1+1/(t/2)))^3))*(AP*KP)*wsum (rho0 t) y)+
      offBd t s Qi Q L c0 (2*F1) (R+1) y+
      ‖H‖*(δ*wsum (fun _ => 1) y+δ⁻¹*(4*e^2*wsum (fun _ => 1) y+
        (4*(Lf*faceC sf)^2+8)*wsum (fun x => Real.exp (-sf*faceDepth x)) y)) := by
    rw [hoff]
    simp only [Y,bil_add,bil_smul,← wsum_bil,← wsum_dW]
    ring
  rw [hX,hY]
  exact h

/-- **The bare-root constants of `transport_leg`**, uniform in `n,M,R`: rates `t ≤ s` with the decay
of `Ω` (rate `s`, hence also `t`) and of `Ω^{-1}` (rate `t`), and the row sums and the weighted
column sums of `|Ω|` for the weights `1` and `ρ_F`. -/
theorem bare_consts {ν : ℝ} (hν : 0<ν) :
    ∃ t s Q Qi AU K1 KF : ℝ,0<t ∧ t ≤ s ∧ 0 ≤ Q ∧ 0 ≤ Qi ∧ 1 ≤ AU*K1 ∧ 1 ≤ AU*KF ∧
      ∀ (n M : ℕ) [NeZero M] (R : ℕ),
      (∀ i j : Site n M,|bareRoot ν n M i j| ≤ Q*Real.exp (-t*torusSteps i j)) ∧
      (∀ i j : Site n M,|bareRoot ν n M i j| ≤ Q*Real.exp (-s*torusSteps i j)) ∧
      (∀ i j : Site n M,|(bareRoot ν n M)⁻¹ i j| ≤ Qi*Real.exp (-t*torusSteps i j)) ∧
      (∀ l : Site n M,∑ u,(abs (bareRoot ν n M l u)) ≤ AU) ∧
      (∀ u : Site n M,∑ l,(fun _ => (1:ℝ)) l*(abs (bareRoot ν n M l u)) ≤ K1*(fun _ => (1:ℝ)) u) ∧
      (∀ u : Site n M,∑ l,rhoF t (R+1) l*(abs (bareRoot ν n M l u)) ≤ KF*rhoF t (R+1) u) := by
  obtain ⟨s,hs,Q,hQ,hU⟩ := bare_root_decay hν
  obtain ⟨tV,htV,Qi,hQi,hV⟩ := inv_root_decay hν
  set t := min s tV
  have ht : 0<t := lt_min hs htV
  have hts : t ≤ s := min_le_left _ _
  have htV' : t ≤ tV := min_le_right _ _
  set c := Q*(2*(1+1/(s-t/2)))^3
  refine ⟨t,s,Q,Qi,max (Q*(2*(1+1/(s/2)))^3) 1,max c 1,max c 1,ht,hts,hQ.le,hQi.le,?_,?_,?_⟩
  · nlinarith [le_max_right (Q*(2*(1+1/(s/2)))^3) 1,le_max_right c 1]
  · nlinarith [le_max_right (Q*(2*(1+1/(s/2)))^3) 1,le_max_right c 1]
  intro n M _ R
  have mono : ∀ (a b : ℝ),a ≤ b → ∀ i j : Site n M,Real.exp (-b*torusSteps i j) ≤ Real.exp (-a*torusSteps i j) := by
    intro a b hab i j
    have h0 : (0:ℝ) ≤ (torusSteps i j:ℝ) := Nat.cast_nonneg _
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hUt : ∀ i j : Site n M,|bareRoot ν n M i j| ≤ Q*Real.exp (-t*torusSteps i j) := fun i j =>
    (hU n M i j).trans (mul_le_mul_of_nonneg_left (mono t s hts i j) hQ.le)
  refine ⟨hUt,hU n M,fun i j => (hV n M i j).trans (mul_le_mul_of_nonneg_left (mono t tV htV' i j) hQi.le),
    fun l => (row_exp_sum _ hQ.le hs (hU n M) l).trans (le_max_left _ _),fun u => ?_,fun u => ?_⟩
  · have h := weight_move (bareRoot ν n M) hQ.le ht hts (hU n M) zero_le_one le_rfl u
    simp only [zero_mul,add_zero] at h
    simp only [one_mul,mul_one] at h ⊢
    exact h.trans (le_max_left _ _)
  · have h := weight_move (bareRoot ν n M) hQ.le ht hts (hU n M) le_rfl (Real.exp_pos (t*((R+1:ℕ):ℝ))).le u
    simp only [zero_add] at h
    simp only [rhoF]
    refine h.trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

end
end SlabHeat3D
