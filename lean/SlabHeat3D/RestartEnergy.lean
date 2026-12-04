import SlabHeat3D.BiasedMoments
/-! Original path energy on an arbitrary time cell, with the drive recentered
at its left endpoint. The multiplicative loss on a cell of length h is at
most exp(5h), so refinements do not magnify the incoming energy exponentially
in the number of cells. -/
namespace SlabHeat3D
open Set MeasureTheory
open scoped NNReal Topology BigOperators
noncomputable section
variable {n M : ℕ} [NeZero M]

private theorem pot_nonneg (ν : ℝ) {g ε : ℝ} (hg : 0≤g) (hε : 0≤ε) (q : Field n M) :
    0≤potential ν g ε q := by unfold potential; positivity

/-- A momentum translation can use any positive Young parameter h. -/
theorem energy_momentum_add_le (ν : ℝ) {g ε : ℝ} (hg : 0≤g) (hε : 0≤ε)
    (q p w : Field n M) {h : ℝ} (hh : 0<h) :
    energy ν g ε (q,p+w) ≤ (1+h)*energy ν g ε (q,p) + (1+1/h)*(∑ i,w i^2/2) := by
  have hc (i : Site n M) : (p i+w i)^2/2 ≤ (1+h)*(p i)^2/2 + (1+1/h)*(w i)^2/2 := by
    apply (mul_le_mul_iff_of_pos_left hh).mp
    field_simp
    nlinarith only [sq_nonneg (h*p i-w i)]
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hc i)
  simp only [Finset.sum_add_distrib,mul_div_assoc,←Finset.mul_sum] at hs
  change (∑ i,(p i+w i)^2/2)+_ ≤ (1+h)*((∑ i,(p i)^2/2)+_)+_
  have hn := mul_nonneg hh.le (pot_nonneg ν hg hε q)
  linarith only [hs,hn]

def cellDrive (d : ℝ) (z : PreparedSample n M) (a s : ℝ) :=
  (actualDrive d z s).2-(actualDrive d z a).2

/-- Incoming energy enters with a coefficient tending to one with the cell
length. The remaining noise cost involves only increments on this cell. -/
theorem biased_cell_energy_le {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
    (d : ℝ) (z : PreparedSample n M) {a h t K : ℝ} (ha : 0≤a) (hh : 0<h)
    (ht : t ∈ Icc a (a+h)) (hK : 0≤K)
    (hk : ∀ s ∈ Icc a (a+h), driveEnergyCost ν g ε (cellDrive d z a s) ≤ K) :
    energy ν g ε (microPath ν g ε d z t) ≤
      Real.exp (5*h)*(energy ν g ε (microPath ν g ε d z a)+h*K) +
        (1+1/h)*(∑ i,(cellDrive d z a t i)^2/2) := by
  let X := microPath ν g ε d z
  let W := actualDrive d z
  let Z := cellDrive d z a
  let Y := fun s => X s - (W s-W a)
  let F := fun s => energy ν g ε (Y s)
  let A := fun s => F s+(a+h-s)*K
  have hX : Continuous X := (preparedState_continuous hν hg hε d z).comp continuous_real_toNNReal
  have hW : Continuous W := actualDrive_continuous d z
  have hF : Continuous F := (smooth_energy ν g ε).continuous.comp (hX.sub (hW.sub continuous_const))
  have hrec := preparedState_record hν hg hε d (a+h).toNNReal z
  have hT : (0:ℝ) ≤ a+h := by linarith
  let F' := fun s => fderiv ℝ (energy ν g ε) (Y s) (slabDrift ν g ε (X s))
  have hrel (s : ℝ) : X s = ((Y s).1, (Y s).2+Z s) := by
    ext i <;> simp [Y,Z,W,cellDrive,actualDrive,bathKick]
  have hder (s) (hs : s ∈ Ico a (a+h)) : HasDerivWithinAt A (F' s-K) (Ici s) s := by
    have hd := hrec.deriv_sub_drive (smooth_slabDrift ν g ε).continuous
      (show s ∈ Ico 0 ((a+h).toNNReal:ℝ) from ⟨ha.trans hs.1,by simpa only [Real.coe_toNNReal _ hT] using hs.2⟩)
    have hy : HasDerivWithinAt Y (slabDrift ν g ε (X s)) (Ici s) s := by
      have hy' := hd.add_const (W a-W 0)
      have eq (u : ℝ) : Y u = X u-(W u-W 0)+(W a-W 0) := by dsimp only [Y]; abel
      exact hy'.congr (fun u _ => eq u) (eq s)
    have hf := ((smooth_energy ν g ε).differentiable (by simp) (Y s)).hasFDerivAt.comp_hasDerivWithinAt s hy
    have hk' := (((hasDerivAt_const s (a+h)).sub (hasDerivAt_id' s)).mul_const K).hasDerivWithinAt (s:=Ici s)
    simpa [A,F',sub_eq_add_neg] using hf.add hk'
  have hbd (s) (hs : s ∈ Ico a (a+h)) : F' s-K ≤ 4*A s+0 := by
    have he := shifted_energy_drift_le ν hg hε (Y s).1 (Y s).2 (Z s)
    rw [←hrel s,Prod.mk.eta] at he
    have := hk s ⟨hs.1,hs.2.le⟩
    have hp := mul_nonneg (sub_nonneg.mpr hs.2.le) hK
    dsimp only [F',F,A]; linarith only [he,this,hp]
  have h0 : A a ≤ energy ν g ε (X a)+h*K := by simp [A,F,Y]
  have hc : Continuous A := hF.add ((continuous_const.sub continuous_id).mul continuous_const)
  have gr := le_gronwallBound_of_liminf_deriv_right_le (f:=A) (K:=4) (ε:=0)
    hc.continuousOn (fun s hs _ hr => (hder s hs).liminf_right_slope_le hr) h0 hbd t ht
  rw [gronwallBound_ε0] at gr
  have hHe : 0 ≤ energy ν g ε (X a) := add_nonneg (by positivity : 0≤∑ i,(X a).2 i^2/2) (pot_nonneg ν hg hε _)
  have hEt := add_nonneg hHe (mul_nonneg hh.le hK)
  have hgF : F t ≤ (energy ν g ε (X a)+h*K)*Real.exp (4*h) := by
    have he := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (show 4*(t-a)≤4*h by linarith [ht.2])) hEt
    dsimp only [A] at gr
    linarith only [gr,he,mul_nonneg (sub_nonneg.mpr ht.2) hK]
  have hj := energy_momentum_add_le ν hg hε (Y t).1 (Y t).2 (Z t) hh
  rw [←hrel t,Prod.mk.eta] at hj
  apply hj.trans (add_le_add (le_trans (mul_le_mul_of_nonneg_left hgF (by linarith : 0≤1+h)) ?_) le_rfl)
  calc
    (1+h)*((energy ν g ε (X a)+h*K)*Real.exp (4*h)) =
        ((1+h)*Real.exp (4*h))*(energy ν g ε (X a)+h*K) := by ring
    _ ≤ (Real.exp h*Real.exp (4*h))*(energy ν g ε (X a)+h*K) := by
      apply mul_le_mul_of_nonneg_right _ hEt
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      linarith [Real.add_one_le_exp h]
    _ = _ := by rw [←Real.exp_add, show h+4*h=5*h by ring]

/-- Iterating on a uniform grid leaves exp(5T) as the amplification of the
initial energy and of the accumulated drive costs, independently of mesh size. -/
theorem biased_mesh_energy_le {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
    (d : ℝ) (z : PreparedSample n M) {h K U : ℝ} (hh : 0<h) (hK : 0≤K) (hU : 0≤U)
    (N : ℕ)
    (hk : ∀ j : ℕ, j<N → ∀ s ∈ Icc ((j:ℝ)*h) ((j:ℝ)*h+h),
      driveEnergyCost ν g ε (cellDrive d z ((j:ℝ)*h) s) ≤ K)
    (hu : ∀ j : ℕ, j<N → ∀ s ∈ Icc ((j:ℝ)*h) ((j:ℝ)*h+h),
      (1+1/h)*(∑ i,(cellDrive d z ((j:ℝ)*h) s i)^2/2) ≤ U)
    {j : ℕ} (hj : j<N) {t : ℝ} (ht : t ∈ Icc ((j:ℝ)*h) ((j:ℝ)*h+h)) :
    energy ν g ε (microPath ν g ε d z t) ≤
      Real.exp (5*((N:ℝ)*h))*(energy ν g ε z.1+(N:ℝ)*(h*K+U)) := by
  let E := fun s => energy ν g ε (microPath ν g ε d z s)
  let E₀ := energy ν g ε z.1
  let C := h*K+U
  have hC : 0≤C := add_nonneg (mul_nonneg hh.le hK) hU
  have he0 : 0≤E₀ := add_nonneg (by positivity : 0≤∑ i,z.1.2 i^2/2) (pot_nonneg ν hg hε _)
  have step {k : ℕ} (hkN : k<N) {s : ℝ} (hs : s ∈ Icc ((k:ℝ)*h) ((k:ℝ)*h+h)) :
      E s ≤ Real.exp (5*h)*(E ((k:ℝ)*h)+C) := by
    have he := biased_cell_energy_le hν hg hε d z (mul_nonneg (Nat.cast_nonneg _) hh.le) hh hs hK (hk k hkN)
    have h1 := hu k hkN s hs
    have eh := Real.one_le_exp (by positivity : 0≤5*h)
    have h2 := mul_le_mul_of_nonneg_right eh hU
    dsimp only [E,C]
    nlinarith only [he,h1,h2]
  have propagate {k : ℕ} {s : ℝ} (hkN : k<N) (hs : s ∈ Icc ((k:ℝ)*h) ((k:ℝ)*h+h))
      (hprev : E ((k:ℝ)*h) ≤ Real.exp (5*((k:ℝ)*h))*(E₀+(k:ℝ)*C)) :
      E s ≤ Real.exp (5*(((k+1:ℕ):ℝ)*h))*(E₀+((k+1:ℕ):ℝ)*C) := by
    apply (step hkN hs).trans
    rw [Nat.cast_succ,show 5*(((k:ℝ)+1)*h)=5*h+5*((k:ℝ)*h) by ring,Real.exp_add]
    have hh1 := mul_le_mul_of_nonneg_right (Real.one_le_exp (by positivity : 0≤5*((k:ℝ)*h))) hC
    have h1 : E ((k:ℝ)*h)+C ≤ Real.exp (5*((k:ℝ)*h))*(E₀+((k:ℝ)+1)*C) := by nlinarith only [hprev,hh1]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h1 (Real.exp_pos (5*h)).le
  have grid (k : ℕ) (hkN : k≤N) : E ((k:ℝ)*h) ≤ Real.exp (5*((k:ℝ)*h))*(E₀+(k:ℝ)*C) := by
    induction k with
    | zero => simp [E,E₀,microPath,preparedState_zero hν hg hε]
    | succ k ih =>
      apply propagate (Nat.lt_of_succ_le hkN) _ (ih (by omega))
      rw [Nat.cast_succ,add_mul,one_mul]
      exact ⟨by linarith,le_rfl⟩
  apply (propagate hj ht (grid j hj.le)).trans
  have hNat : ((j+1:ℕ):ℝ) ≤ (N:ℝ) := by exact_mod_cast hj
  exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hNat hh.le) (by norm_num)))
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hNat hC)) (by positivity) (Real.exp_pos _).le

omit [NeZero M] in
private theorem friction_nonneg (i : Site n M) : 0≤friction i := by
  unfold friction
  split_ifs <;> norm_num

/-- Polynomial bound for the actual drive cost, including all slab bonds.
The constant is independent of the time grid and of the bath bias. -/
theorem drive_cost_quartic_envelope (ν : ℝ) {g ε : ℝ} (hg : 0≤g) (hε : 0≤ε) :
    ∃ C : ℝ, 0≤C ∧ ∀ (r : ℝ) (_ : 0≤r) (w : Field n M) (_ : ∀ i, |w i|≤r),
      driveEnergyCost ν g ε w ≤ C*(1+r^4) := by
  let C := 4*((∑ _i : Site n M, (ν^2/2+ε/4)) +
    g/2*((∑ _j : Fin n, ∑ _a : Face M, (4:ℝ)) + ∑ _i : Site n M,(4+4:ℝ))) +
    ∑ i : Site n M, friction i/4
  have hfr := friction_nonneg (n:=n) (M:=M)
  have hf0 : 0≤∑ i : Site n M, friction i/4 := Finset.sum_nonneg (fun i _ => div_nonneg (hfr i) (by norm_num))
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro r hr w hw
  let B := 1+r^4
  have hsq (i : Site n M) : (w i)^2≤B := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (hw i) 2
    rw [sq_abs] at h
    dsimp only [B]
    nlinarith only [h,sq_nonneg (r^2-1),sq_nonneg r]
  have h4 (i : Site n M) : (w i)^4≤B := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (hw i) 4
    rw [(show Even (4:ℕ) by decide).pow_abs] at h
    dsimp [B]; linarith
  have hedge (i j : Site n M) : (w i-w j)^2≤4*B := by
    nlinarith only [hsq i,hsq j,sq_nonneg (w i+w j)]
  have hsite (i : Site n M) : ν^2*(w i)^2/2 + ε*(w i)^4/4 ≤ ν^2*B/2+ε*B/4 :=
    add_le_add (by gcongr; exact hsq i) (by gcongr; exact h4 i)
  have hnorm := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => Finset.sum_le_sum (s:=Finset.univ)
    (fun (a : Face M) _ => hedge (Fin.succ j,a) (Fin.castSucc j,a)))
  have htrans := Finset.sum_le_sum (s:=Finset.univ) (fun (i : Site n M) _ =>
    add_le_add (hedge (i.1,shiftY i.2) i) (hedge (i.1,shiftZ i.2) i))
  have hf := Finset.sum_le_sum (s:=Finset.univ) (fun (i : Site n M) _ =>
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hsq i) (hfr i)) (by norm_num : 0≤(4:ℝ)))
  apply (add_le_add (mul_le_mul_of_nonneg_left (add_le_add (Finset.sum_le_sum (fun i _ => hsite i))
    (mul_le_mul_of_nonneg_left (add_le_add hnorm htrans) (by positivity : 0≤g/2))) (by norm_num : 0≤(4:ℝ))) hf).trans_eq
  simp only [C,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,div_eq_mul_inv]
  simp_rw [mul_assoc (friction _) B _,mul_comm B (4:ℝ)⁻¹,←mul_assoc (friction _) _ B]
  rw [←Finset.sum_mul,←Finset.sum_mul]
  ring

omit [NeZero M] in
private theorem cell_bath_bound {r d a t : ℝ} (hr : 0≤r) (hd : |d|≤2)
    (z : PreparedSample n M)
    (hw : ∀ (b : Bool) (j : Face M), |faceRecord z.2 b t j-faceRecord z.2 b a j|≤r)
    (i : Site n M) : |cellDrive d z a t i| ≤ 4*r := by
  have h := abs_le.mp hd
  have amp {S : ℝ} (hS : 0≤S) (hS' : S≤4) : |Real.sqrt S| ≤ 2 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg S)]
    nlinarith only [Real.sq_sqrt hS,hS',Real.sqrt_nonneg S]
  have L := amp (S:=2*(1+d/2)) (by linarith [h.1]) (by linarith [h.2])
  have R := amp (S:=2*(1-d/2)) (by linarith [h.2]) (by linarith [h.1])
  have one (b : Bool) (i₀ : Fin (n+1)) (A : ℝ) (hA : |A|≤2) :
      |(if i.1=i₀ then A*faceRecord z.2 b t i.2 else 0)-(if i.1=i₀ then A*faceRecord z.2 b a i.2 else 0)| ≤ 2*r := by
    split_ifs
    · rw [←mul_sub,abs_mul]
      exact mul_le_mul hA (hw b i.2) (abs_nonneg _) (by norm_num)
    · simp; positivity
  have l := one false 0 _ L
  have r' := one true (Fin.last n) _ R
  simp only [cellDrive,actualDrive,bathKick,Pi.sub_apply]
  rw [show ∀ v w x y : ℝ, v+w-(x+y)=(v-x)+(w-y) by intros; ring]
  exact (abs_add_le ..).trans (by linarith only [l,r'])

/-- One deterministic bound works for every physical temperature bias on the
same sample. The coefficient of the quartic increment cost depends on elapsed
time, not on how finely the record is partitioned. -/
theorem physical_uniform_mesh_energy {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) :
    ∃ C : ℝ, 0≤C ∧ ∀ (h r : ℝ) (_ : 0<h) (_ : 0≤r) (N : ℕ) (z : PreparedSample n M)
      (_ : ∀ j : ℕ, j<N → ∀ s ∈ Icc ((j:ℝ)*h) ((j:ℝ)*h+h), ∀ (b : Bool) (i : Face M),
        |faceRecord z.2 b s i-faceRecord z.2 b ((j:ℝ)*h) i| ≤ r)
      (d : ℝ) (_ : |d|≤2) (j : ℕ) (_ : j<N) (t : ℝ) (_ : t ∈ Icc ((j:ℝ)*h) ((j:ℝ)*h+h)),
      energy ν g ε (microPath ν g ε d z t) ≤ Real.exp (5*((N:ℝ)*h))*(energy ν g ε z.1 +
        ((N:ℝ)*h)*C*(1+(4*r)^4) + (N:ℝ)*(1+1/h)*(Fintype.card (Site n M):ℝ)*(4*r)^2/2) := by
  obtain ⟨C,hC,hcost⟩ := drive_cost_quartic_envelope (n:=n) (M:=M) ν hg hε
  refine ⟨C,hC,?_⟩
  intro h r hh hr N z hW d hd j hj t ht
  have hb (k : ℕ) (hk : k<N) (s : ℝ) (hs : s ∈ Icc ((k:ℝ)*h) ((k:ℝ)*h+h)) :=
    cell_bath_bound hr hd z (hW k hk s hs)
  let K := C*(1+(4*r)^4)
  let U := (1+1/h)*((Fintype.card (Site n M):ℝ)*(4*r)^2/2)
  have hu (k : ℕ) (hk : k<N) (s : ℝ) (hs : s ∈ Icc ((k:ℝ)*h) ((k:ℝ)*h+h)) :
      (1+1/h)*(∑ i,(cellDrive d z ((k:ℝ)*h) s i)^2/2) ≤ U := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h' := Finset.sum_le_sum (s:=Finset.univ) (fun (i : Site n M) _ =>
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hb k hk s hs i) 2) (by norm_num : 0≤(2:ℝ)))
    simpa [sq_abs,mul_div_assoc] using h'
  have hb' := biased_mesh_energy_le hν hg hε d z hh (by dsimp [K]; positivity : 0≤K)
    (by dsimp [U]; positivity : 0≤U) N (fun k hk s hs => hcost _ (by positivity) _ (hb k hk s hs)) hu hj ht
  apply hb'.trans_eq
  dsimp only [K,U]
  ring

/-- Unweighted Brownian increments on all cells and both faces, indexed by local
time in a single cell. Its sup norm is common to all choices of bath bias. -/
def meshNoise (h : ℝ≥0) (N : ℕ) (z : PreparedSample n M) :
    C(Icc (0:ℝ) (h:ℝ), (Fin N × BathPort M) → ℝ) :=
  ⟨fun t k => faceRecord z.2 k.2.1 ((k.1.val:ℝ)*h+t) k.2.2 -
    faceRecord z.2 k.2.1 ((k.1.val:ℝ)*h) k.2.2, by
    apply continuous_pi
    intro k
    exact (((continuous_apply k.2.2).comp (faceRecord_continuous z.2 k.2.1)).comp
      (continuous_const.add continuous_subtype_val)).sub continuous_const⟩

theorem meshNoise_measurable (h : ℝ≥0) (N : ℕ) :
    Measurable (meshNoise (n:=n) (M:=M) h N) := by
  apply (ProbabilityTheory.ContinuousMap.measurable_iff_eval _).mpr
  intro t
  apply measurable_pi_lambda
  intro k
  exact ((ProbabilityTheory.measurable_brownian _).comp ((measurable_pi_apply k.2).comp measurable_snd)).sub
    ((ProbabilityTheory.measurable_brownian _).comp ((measurable_pi_apply k.2).comp measurable_snd))

/-- Quantified directly on the original sample, with a measurable finite
noise amplitude and no assumed upper bound on the increments or energy. -/
theorem physical_oscillation_energy {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) :
    ∃ C : ℝ, 0≤C ∧ ∀ (h : ℝ≥0) (_ : 0<h) (N : ℕ) (z : PreparedSample n M)
      (d : ℝ) (_ : |d|≤2) (j : Fin N) (t : ℝ) (_ : t ∈ Icc ((j.val:ℝ)*h) ((j.val:ℝ)*h+h)),
      energy ν g ε (microPath ν g ε d z t) ≤ Real.exp (5*((N:ℝ)*h))*(energy ν g ε z.1 +
        ((N:ℝ)*h)*C*(1+(4*‖meshNoise h N z‖)^4) +
        (N:ℝ)*(1+1/(h:ℝ))*(Fintype.card (Site n M):ℝ)*(4*‖meshNoise h N z‖)^2/2) := by
  obtain ⟨C,hC,he⟩ := physical_uniform_mesh_energy (n:=n) (M:=M) hν hg hε
  refine ⟨C,hC,?_⟩
  intro h hh N z d hd j t ht
  apply he h ‖meshNoise h N z‖ hh (norm_nonneg _) N z _ d hd j.val j.isLt t ht
  intro k hk s hs b i
  let v : Icc (0:ℝ) (h:ℝ) := ⟨s-(k:ℝ)*h,by constructor <;> linarith [hs.1,hs.2]⟩
  let p : Fin N × BathPort M := (⟨k,hk⟩,b,i)
  have hh' := ((pi_norm_le_iff_of_nonneg (norm_nonneg (meshNoise h N z v))).mp le_rfl p).trans
    ((meshNoise h N z).norm_coe_le_norm v)
  simpa [meshNoise,v,p] using hh'

end
end SlabHeat3D
