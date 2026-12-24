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

end
end SlabHeat3D
