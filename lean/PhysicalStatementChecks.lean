import SlabHeat3D

/-! Checks written against the observable and normalization of the paper.
The volume, cut, nonlinearity and time are quantified after the storage
constant. This file exports no additional physical theorem. -/
open SlabHeat3D MeasureTheory ProbabilityTheory Set
open scoped NNReal ProbabilityTheory Matrix
set_option backward.isDefEq.respectTransparency false
noncomputable section
set_option autoImplicit false

example {n M : ℕ} [NeZero M] (hn : 0< n) {ν g ε : ℝ} (hν : 0< ν) (hg : 0≤ g)
    (hε : 0≤ ε) (T : ℝ≥0) (hT : 0< T) :
    let μ := preparedLaw n M ν g ε
    let Q := fun d (z : PreparedSample n M) => recordQ ν g ε T (microPath ν g ε d z)
    let J := deriv (fun d => ∫ z,Q d z ∂μ) 0/((M:ℝ)^2*(T:ℝ))
    J=(∫ z,(Q 0 z)^2 ∂μ)/(2*(M:ℝ)^2*(T:ℝ)) ∧ J ∈ Icc (0:ℝ) (1/2) :=
  physical_net_heat_response (M:=M) hν hg hε hn hT

example {n M : ℕ} [NeZero M] (hn : 0< n) {ν g ε : ℝ} (hν : 0< ν) (hg : 0≤ g)
    (hε : 0≤ ε) (T : ℝ≥0) :
    HasDerivAt (fun d => ∫ z,recordQ ν g ε T (microPath ν g ε d z) ∂preparedLaw n M ν g ε)
      ((M:ℝ)^2*(T:ℝ)/2-∫ t in (0:ℝ)..T,((T:ℝ)-t)*
        (∫ z,equilibriumSourceAt ν g ε 0 z * equilibriumSourceAt ν g ε t z ∂preparedLaw n M ν g ε)) 0 :=
  physical_heat_correlation_derivative (M:=M) hν hg hε hn T

example (ν g : ℝ) (hν : 0< ν) (hg : 0≤ g) :
    ∃ C : ℝ, 0≤ C ∧ ∀ (n M : ℕ) [NeZero M] (ε : ℝ), 0≤ ε → ε≤1 →
      ∀ (j : Fin n) (T : ℝ≥0), 0< T →
        let μ := preparedLaw n M ν g ε
        let ξ := fun z : PreparedSample n M => microPath ν g ε 0 z
        let Y := fun z => ∫ t in (0:ℝ)..T,sectionCurrent g (ξ z t).1 (ξ z t).2 j
        let Q := fun z => recordQ ν g ε T (ξ z)
        Var[planeStorage (M:=M) ν g ε j;gibbs n M ν g ε]≤((n:ℝ)+1)*(M:ℝ)^2*C ∧
          |Real.sqrt ((∫ z,Y z^2 ∂μ)/(2*(M:ℝ)^2*(T:ℝ)))-
            Real.sqrt ((∫ z,Q z^2 ∂μ)/(2*(M:ℝ)^2*(T:ℝ)))|≤ Real.sqrt (2*C*((n:ℝ)+1)/(T:ℝ)) := by
  refine ⟨storageVarianceConstant ν g,storageVarianceConstant_nonneg ν g,?_⟩
  intro n M _ ε hε hε1 j T hT
  dsimp only
  refine ⟨?_,physical_uniform_plane_fluctuation (M:=M) hν hg hε hε1 j hT⟩
  have h := physical_plane_storage_variance (M:=M) hν hg hε hε1 j
  have card : (Fintype.card (Site n M):ℝ)=((n:ℝ)+1)*(M:ℝ)^2 := by simp [Site,Fintype.card_prod,pow_two]
  rwa [card] at h
example (ν g : ℝ) (hν : 0< ν) (hg : 0≤ g) :
    ∃ K : ℝ, 0≤ K ∧ ∀ (n M : ℕ) [NeZero M] (ε : ℝ), 0≤ ε → ε≤1 →
      ∀ (j : Fin n) (T : ℝ≥0), 0< T →
        let μ := preparedLaw n M ν g ε
        let Y := fun d (z : PreparedSample n M) => ∫ t in (0:ℝ)..T,
          sectionCurrent g (microPath ν g ε d z t).1 (microPath ν g ε d z t).2 j
        let Q := fun z => recordQ ν g ε T (microPath ν g ε 0 z)
        let V := (∫ z,Q z^2 ∂μ)/(2*(M:ℝ)^2*(T:ℝ))
        let F := (∫ z,(Y 0 z)^2 ∂μ)/(2*(M:ℝ)^2*(T:ℝ))
        |deriv (fun d => ∫ z,Y d z ∂μ) 0/((M:ℝ)^2*(T:ℝ))-V| + |Real.sqrt F-Real.sqrt V| ≤
          K*Real.sqrt (((n:ℝ)+1)/(T:ℝ)) := by
  let C := storageVarianceConstant ν g
  refine ⟨Real.sqrt C+Real.sqrt (2*C),by positivity,?_⟩
  intro n M _ ε hε hε1 j T hT
  exact physical_uniform_plane_storage hν hg hε hε1 j hT

example {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0< ν) (hg : 0≤ g) (hε : 0≤ ε)
    (j : Fin n) (T : ℝ≥0) :
    HasDerivAt (fun d => ∫ z,planeStorage ν g ε j (microPath ν g ε d z T) ∂preparedLaw n M ν g ε)
      (∫ u in (0:ℝ)..T,∫ x,sigma x.2 *
        (∫ w,planeStorage ν g ε j (microPath ν g ε 0 (x,w) u) ∂bathLaw M) ∂gibbs n M ν g ε) 0 :=
  physical_terminal_storage_response hν hg hε j T


example {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0< ν) (hg : 0≤ g) (hε : 0≤ ε)
    (j : Fin n) :
    let W := planeStorage (M:=M) ν g ε j
    let G := gibbs n M ν g ε
    2*(∫ x,Real.sqrt ((n:ℝ)/(M:ℝ)^2)*sigma x.2*W x ∂G)^2 ≤
      ∫ x,W x*(-(n:ℝ)*generator ν g ε 0 W x) ∂G :=
  physical_transit_source_cost hν hg hε (planeStorage_temperate ν g ε j)

example {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0< ν) (hg : 0≤ g) (hε : 0≤ ε)
    (hn : 0< n) (s : ℝ≥0) (hs : 0< s) :
    let T : ℝ≥0 := n*s
    let J := deriv (fun d => ∫ z,recordQ ν g ε T (microPath ν g ε d z) ∂preparedLaw n M ν g ε) 0/
      ((M:ℝ)^2*(T:ℝ))
    let B := fun x : Phase n M => Real.sqrt ((n:ℝ)/(M:ℝ)^2)*sigma x.2
    J=1/2-∫ r in (0:ℝ)..s,(1-r/(s:ℝ))*
      (∫ x,B x*(∫ w,B (microPath ν g ε 0 (x,w) ((n:ℝ)*r)) ∂bathLaw M) ∂gibbs n M ν g ε) :=
  (physical_transit_triangle hν hg hε hn (M:=M) hs).1

example {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0< ν) (hg : 0≤ g) (hε : 0≤ ε) (hn : 0< n)
    (f : Phase n M → ℝ) (hm : Measurable f) (hf : MemLp f 2 (gibbs n M ν g ε)) {s : ℝ≥0} (hs : 0< s) :
    let G := gibbs n M ν g ε
    let c := fun r : ℝ => ∫ x, (Real.sqrt ((n:ℝ)/(M:ℝ)^2)*sigma x.2)*
      (∫ w,f (microPath ν g ε 0 (x,w) ((n:ℝ)*r)) ∂bathLaw M) ∂G
    |(s:ℝ)⁻¹*(∫ r in (0:ℝ)..s,c r)|≤ Real.sqrt (∫ x,f x^2 ∂G)/Real.sqrt (s:ℝ) ∧
      |∫ r in (0:ℝ)..s,(1-r/(s:ℝ))*c r|≤(2/3)*Real.sqrt (s:ℝ)*Real.sqrt (∫ x,f x^2 ∂G) :=
  ⟨physical_transit_preparation_cost hν hg hε hn hm hf hs,
    physical_transit_residual_cost hν hg hε hn hm hf hs⟩

example {n M : ℕ} [NeZero M] {ν g ε d : ℝ} (hν : 0< ν) (hg : 0≤ g) (hε : 0≤ ε) (hd : |d|≤2)
    {f : Phase n M → ℝ} (hf : Function.HasTemperateGrowth f) :
    Filter.Tendsto (fun t : ℝ => ∫ z,((f (microPath ν g ε d z t)-
      f (z.1+(actualDrive d z t-actualDrive d z 0)))/t-
      fderiv ℝ f z.1 (slabDrift ν g ε z.1))^2 ∂preparedLaw n M ν g ε)
      (nhdsWithin (0:ℝ) (Ioi 0)) (nhds 0) :=
  physical_trial_drift_mean_square hν hg hε hf hd

attribute [local fun_prop] phase_momentum_temperate

example {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0< ν) (hg : 0≤ g) (hε : 0≤ ε)
    {f : Phase n M → ℝ} (hf : Function.HasTemperateGrowth f) :
    let B := fun x : Phase n M => Real.sqrt ((n:ℝ)/(M:ℝ)^2)*sigma x.2
    Filter.Tendsto (fun h : ℝ => ∫ z : PreparedSample n M,
      B z.1*((f (microPath ν g ε 0 z h)-f z.1)/h) ∂preparedLaw n M ν g ε)
      (nhdsWithin (0:ℝ) (Ioi 0)) (nhds (∫ x,B x*generator ν g ε 0 f x ∂gibbs n M ν g ε)) := by
  intro B
  have hB : Function.HasTemperateGrowth B := by dsimp only [B,sigma]; simp only [div_eq_mul_inv]; fun_prop
  exact physical_weighted_generator_limit hν hg hε hf hB.1.continuous.measurable
    (physical_trial_L2 hν hg hε hB) (by norm_num)

example {n M : ℕ} [NeZero M] {f : Phase n M → ℝ} (hf : Function.HasTemperateGrowth f)
    (x : Phase n M) {d : ℝ} (hd : |d|≤2) (ν g ε : ℝ) :
    let v := scaledPortKick (n:=n) (M:=M) (portAmp d)
    (∫ w,fderiv ℝ (fun y => fderiv ℝ f y (v w)) x (v w)/2 ∂reservoirNormals M)=
      generator ν g ε d f x-fderiv ℝ f x (slabDrift ν g ε x) :=
  physical_kick_face_diffusion hf x hd

/-- No source rescaling at a nonzero deterministic microscopic time. -/
example {n M : ℕ} [NeZero M] (hn : 0< n) {ν g ε t : ℝ} (hν : 0< ν) (hg : 0≤ g)
    (hε : 0≤ ε) (ht : 0≤ t) {a p : Phase n M → ℝ} (hm : Measurable a)
    (ha : MemLp a 2 (gibbs n M ν g ε)) (hp : Function.HasTemperateGrowth p) :
    HasDerivWithinAt (fun r : ℝ => ∫ z : PreparedSample n M,a z.1*p (microPath ν g ε 0 z r) ∂preparedLaw n M ν g ε)
      (∫ z : PreparedSample n M,a z.1*generator ν g ε 0 p (microPath ν g ε 0 z t) ∂preparedLaw n M ν g ε) (Ioi t) t :=
  physical_micro_pair_right_derivative hν hg hε hn hm ha hp ht

/-- Expanded area, microscopic time, signed source and generator residual. -/
example {n M : ℕ} [NeZero M] (hn : 0< n) {ν g ε : ℝ} (hν : 0< ν) (hg : 0≤ g)
    (hε : 0≤ ε) {p : Phase n M → ℝ} (hp : Function.HasTemperateGrowth p) (s : ℝ≥0) (hs : 0< s) :
    let T : ℝ≥0 := n*s
    let μ := gibbs n M ν g ε
    let B := fun x : Phase n M => Real.sqrt ((n:ℝ)/(M:ℝ)^2)*sigma x.2
    let I := 1/2-∫ x,B x*p x ∂μ
    let Q := fun d (z : PreparedSample n M) => recordQ ν g ε T (microPath ν g ε d z)
    let C := Real.sqrt (∫ x,p x^2 ∂μ)/Real.sqrt (s:ℝ)+
      (2/3)*Real.sqrt (s:ℝ)*Real.sqrt (∫ x,(B x+(n:ℝ)*generator ν g ε 0 p x)^2 ∂μ)
    |deriv (fun d => ∫ z,Q d z ∂preparedLaw n M ν g ε) 0/((M:ℝ)^2*(T:ℝ))-I|≤ C ∧
      |(∫ z,(Q 0 z)^2 ∂preparedLaw n M ν g ε)/(2*(M:ℝ)^2*(T:ℝ))-I|≤ C :=
  physical_finite_slab_trial_bound hν hg hε hn hp hs

example {n M : ℕ} [NeZero M] (hn : 0< n) {ν g ε a b : ℝ} (hν : 0< ν) (hg : 0≤ g)
    (hε : 0≤ ε) (hε1 : ε≤1) {p : Phase n M → ℝ} (hp : Function.HasTemperateGrowth p)
    (ha : 1≤ a) (s : ℝ≥0) (hs : (s:ℝ)∈Icc a b) (j : Fin n) :
    let μ := gibbs n M ν g ε
    let T : ℝ≥0 := n*s
    let Y := fun d (z : PreparedSample n M) => planeHeat g j T (microPath ν g ε d z)
    let B := fun x : Phase n M => Real.sqrt ((n:ℝ)/(M:ℝ)^2)*sigma x.2
    let I := 1/2-∫ x,B x*p x ∂μ
    let C := (transitStorageConstant ν g+Real.sqrt (∫ x,p x^2 ∂μ))/Real.sqrt a+
      (2/3)*Real.sqrt b*Real.sqrt (∫ x,(B x+(n:ℝ)*generator ν g ε 0 p x)^2 ∂μ)
    |deriv (fun d => ∫ z,Y d z ∂preparedLaw n M ν g ε) 0/((M:ℝ)^2*(T:ℝ))-I|≤ C ∧
      |(∫ z,(Y 0 z)^2 ∂preparedLaw n M ν g ε)/(2*(M:ℝ)^2*(T:ℝ))-I|≤ C :=
  physical_finite_slab_plane_window hν hg hε hε1 hn hp ha s hs.1 hs.2 j

/-- The source used in the effective quadratic inverse grows like sqrt(n),
even though its face representation has squared norm one half. -/
example {n M : ℕ} [NeZero M] (hn : 0< n) {ν g ε : ℝ} (hν : 0< ν) (hg : 0≤ g) (hε : 0≤ ε) :
    (∫ x : Phase n M,(Real.sqrt ((n:ℝ)/(M:ℝ)^2)*sigma x.2)^2 ∂gibbs n M ν g ε)=(n:ℝ) :=
  physical_transit_source_norm_sq hn hν hg hε

/-- Read both signs and both faces directly on the original source. -/
example {n M : ℕ} [NeZero M] (hn : 0< n) {ν g ε : ℝ} (hν : 0< ν) (hg : 0≤ g) (hε : 0≤ ε)
    {u : Phase n M → ℝ} (hu : GibbsEvenGrade ν g ε 2 u) :
    let B := fun x : Phase n M => Real.sqrt ((n:ℝ)/(M:ℝ)^2)*sigma x.2
    let W := fun x : Phase n M => Real.sqrt ((n:ℝ)/(M:ℝ)^2)*
      ((∑ a : Face M,x.2 (left a)*x.1 (left a)^3)-∑ a : Face M,x.2 (right a)*x.1 (right a)^3)
    let b := ((n:ℝ)*ε)*(∫ x,u x*W x ∂gibbs n M ν g ε)
    (∫ x,u x*(-(n:ℝ)*generator ν g ε 0 B x) ∂gibbs n M ν g ε)=b ∧
      (∫ x,B x*(-(n:ℝ)*generator ν g ε 0 u x) ∂gibbs n M ν g ε)= -b := by
  have h := physical_quadratic_fourth_pairings hν hg hε hn transit_source_polynomial hu
  dsimp only at h; rw [physical_boundary_quartic_source] at h; exact h

/-- The polynomial cutoff fixes the unmodified microscopic residual in
interacting Gibbs L²; equality of projected matrix entries is weaker. -/
example {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0< ν) (hg : 0≤ g) (hε : 0≤ ε)
    {k : ℕ} {p : Phase n M → ℝ} (hp : ParityPolynomial (Phase n M) (2*k) p) :
    let z := fun x : Phase n M => Real.sqrt ((n:ℝ)/(M:ℝ)^2)*sigma x.2+(n:ℝ)*generator ν g ε 0 p x
    let Z := (physical_trial_L2 hν hg hε (transit_trial_residual_temperate ν g ε hp.temperate)).toLp z
    gibbsPolynomialCutoff hν hg hε (2*k+2) Z=Z := by
  simpa only [Nat.mul_succ] using physical_full_residual_cutoff hν hg hε hp

/-- The early ascent test has no hidden sign restriction on epsilon in
the differential expression and retains every physical site. -/
example {n M : ℕ} [NeZero M] (ν g ε bias : ℝ) (p : Phase n M → ℝ) (x : Phase n M) :
    generator ν g ε bias p x=generator ν g 0 bias p x-
      ε*∑ i : Site n M,(x.1 i)^3*momentumD i p x :=
  physical_generator_quartic_split ν g ε bias p x


/-- At the parameters of the paper the fixed point yields the diagonal of
the inverse of the free/periodic stiffness with the actual incidence matrix. -/
example {n M : ℕ} [NeZero M] {ε : ℝ} (he : 0≤ ε) (h : 3*ε<1) :
    ∃! v : Field n M,(∀ i,0≤ v i) ∧ ∀ i,v i=
      (Matrix.diagonal (fun j => (1:ℝ)+3*ε*v j)+
        (slabIncidence (n:=n) (M:=M)).transpose*slabIncidence : Matrix (Site n M) (Site n M) ℝ)⁻¹ i i := by
  have hs : 3*ε<(1:ℝ)^4 := by simpa using h
  obtain ⟨hb,eq,u⟩ := physical_hartree_self_consistent (n:=n) (M:=M) (ν:=1) (g:=1) (by norm_num) (by norm_num) he hs
  refine ⟨_,⟨fun i => (hb i).1.le,?_⟩,?_⟩
  · simpa [hartreeMatrix] using eq
  · intro w hw; apply u w hw.1; simpa [hartreeMatrix] using hw.2

/-- At unit pinning the factorial-normalized coefficients have the
constant 48 for every thickness and every transverse size. -/
example {n M : ℕ} [NeZero M] {g ε : ℝ} (hg : 0≤ g) (he : 0≤ ε) (hs : 3*ε<(1:ℝ)^4)
    (C : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) :
    let U := hartreeEnergyRoot n M (ν:=1) (by norm_num) hg he hs
    24*(∑ t,energyR2 U⁻¹ C t^2)≤48*(2*(∑ a,∑ b,C a b^2)) := by
  simpa [quarticCoeffSq,quadraticCoeffSq,Nat.factorial] using
    physical_R2_factorial_bound (n:=n) (M:=M) (ν:=1) (by norm_num) hg he hs C

/-- Both physical face sums remain in the energy of a one-leg mode. -/
example {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hv : 0< ν) (hg : 0≤ g) (he : 0≤ ε) (hs : 3*ε< ν^4)
    (y : SlabCoord (Site n M) → ℝ) :
    let U := hartreeEnergyRoot n M hv hg he hs
    (∑ a,y a*energyLinearDrift U y a)+
      ((∑ a : Face M,y (.inr (left a))^2)+∑ a : Face M,y (.inr (right a))^2)=0 := by
  have h := physical_hartree_drift_dissipation hv hg he hs y
  exact add_eq_zero_iff_eq_neg.mpr h

/-- This bound is allowed to grow linearly in the true return time;
there is no assumption of positivity of the integrated pairing. -/
example {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hv : 0< ν) (hg : 0≤ g) (he : 0≤ ε) (hs : 3*ε< ν^4)
    (C : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) (hc : ∀ a b,C a b=C b a) :
    |2*(∑ a,∑ b,C a b*physicalFourthReturn hv hg he hs C a b)|≤
      (n:ℝ)*((48/ν^6)*(2*(∑ a,∑ b,C a b^2))) := by
  simpa [quadraticTensorPair,quadraticCoeffSq,Nat.factorial] using physical_fourth_return_diagonal_bound hv hg he hs C hc


/-- On a two-layer slab the normal operator has one bond and no ghost
spring at either end. -/
example (q : Fin 2 → ℝ) : freeNormal (n:=1) q 0=q 0-q 1 ∧ freeNormal (n:=1) q 1=q 1-q 0 := by
  simp [freeNormal]

/-- At period two a Nyquist wave sees the repeated transverse bond.
The zero wave has zero transverse stiffness. -/
example : transverseSymbol ((1,0):Face 2)=4 ∧ transverseSymbol ((0,0):Face 2)=0 := by
  have h1 : transverseFrequency (1:ZMod 2)=Real.pi := by
    unfold transverseFrequency; rw [show (1:ZMod 2).val=1 by decide]; norm_num
  have h0 : transverseFrequency (0:ZMod 2)=0 := by simp [transverseFrequency]
  constructor <;> rw [transverse_symbol_cosine] <;> norm_num [h1,h0]

/-- All four coincident slots give a factor 16 before the 4! metric.
This test would detect omission of the three exchange contractions. -/
example {J : Type*} [Fintype J] (a b : J → ℝ) :
    (threeOneOrbit a a ⬝ᵥ threeOneOrbit b b)=16*(a ⬝ᵥ b)^4 := by
  rw [three_one_orbit_pair]; ring

/-- At unit pinning the old linear-in-n bound can now use the actual
integral of the maximum of the native position covariance entries. -/
example {n M : ℕ} [NeZero M] {ε : ℝ} (he : 0≤ ε) (hs : 3*ε<(1:ℝ)^4)
    (X Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) (hx : ∀ a b,X a b=X b a) :
    let U := hartreeEnergyRoot n M (ν:=1) (g:=1) (by norm_num) (by norm_num) he hs
    |quadraticTensorPair X (physicalFourthReturn (ν:=1) (g:=1) (by norm_num) (by norm_num) he hs Y)|≤
      (48*(quadraticTensorNorm X*quadraticTensorNorm Y))*(∫ t in (0:ℝ)..(n:ℝ),positionMaximum U U⁻¹ t) := by
  simpa using physical_return_integrated_covariance (ν:=1) (g:=1) (by norm_num) (by norm_num) he hs X Y hx

/-- When the slab has one layer, closing the normal edge adds zero energy. -/
example {M : ℕ} [NeZero M] (v q : Field 0 M) (ν g ε : ℝ) :
    (q ⬝ᵥ (torusHartree ν g ε v *ᵥ q))=q ⬝ᵥ (hartreeMatrix ν g ε v *ᵥ q) := by
  rw [torus_bilinear]; simp [left,right]

/-- On two layers the missing periodic spring adds one unit of quadratic form
per face site for a unit displacement jump. This tests the repeated bond. -/
example {M : ℕ} [NeZero M] (v : Field 1 M) (ν g ε : ℝ) :
    let q : Field 1 M := fun i => (i.1.val:ℝ)
    (q ⬝ᵥ (torusHartree ν g ε v *ᵥ q))-(q ⬝ᵥ (hartreeMatrix ν g ε v *ᵥ q))=g*(M:ℝ)^2 := by
  intro q; rw [torus_bilinear]; simp [q,left,right,pow_two]

/-- At thickness ten the prescribed cut keeps layer two and replaces layer three. -/
example {M : ℕ} (v : Field 10 M) (c : ℝ) (a : Face M) :
    cutoffProfile (10/5) v c (2,a)=v (2,a) ∧ cutoffProfile (10/5) v c (3,a)=c := by
  simp [cutoffProfile,endDepth]

/-- At zero coupling the comparison of the complete, damped qq readout is exact for every time. -/
example {n M : ℕ} [NeZero M] (t : ℝ) (ht : 0≤ t) (i j : Site n M) :
    let U := hartreeEnergyRoot n M (ν:=1) (g:=1) (ε:=0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    positionReading U U⁻¹ t i j=cutoffPositionReading n M (ν:=1) (g:=1) (ε:=0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (n/5) t i j := by
  intro U
  obtain ⟨α,_,C,_,h⟩ := physical_cutoff_dynamics (ν:=1) (g:=1) (e:=1/6) (by norm_num) (by norm_num) (by norm_num)
  exact sub_eq_zero.mp (by simpa using h n M 0 (by norm_num) (by norm_num) (n/5) t ht i j)

/-- With one site, unit pinning and both baths on it, q(t) is the critically
damped response. Its Laplace transform at z=1 must equal 3/4. -/
example : timeLaplace 1 (fun t => (cutoffPositionReading 0 1 (ν:=1) (g:=1) (ε:=0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 0 t 0 0:ℂ))=3/4 := by
  have h := physical_cutoff_reflected_synthesis (n:=0) (M:=1) (ν:=1) (ε:=0)
    (by norm_num) (by norm_num) (by norm_num) 0 (z:=1) (by norm_num) 0 0
  have only (f : Face 1 → ℂ) : (∑ k,f k)=f 0 := by
    rw [Finset.sum_eq_single 0]
    · intro j _ hj; exact (hj (Subsingleton.elim _ _)).elim
    · simp
  dsimp only at h
  simp only [only] at h
  norm_num [reflectedGreenValue,transferDenominator,leftTransfer,normalCoefficient,transverseSymbol,
    faceCharacter] at h ⊢
  exact h

/-- Off-diagonal Green entry of the unit two-layer chain. At z=1 its
diagonal is four and its off-diagonal is minus one. -/
example (v : Fin 2 → ℝ) :
    reflectedGreenValue (n:=1) (M:=1) 1 0 v 0 1 0 1=1/15 := by
  norm_num [reflectedGreenValue,transferDenominator,leftTransfer,normalCoefficient,transverseSymbol,faceCharacter]

/-- At a double characteristic root, the division-free recurrence
still yields the linearly growing solution in a constant medium. -/
example : leftTransfer (fun _ => 2) 0 4=4 := by norm_num [leftTransfer]

/-- A single nonzero mass defect changes the two scattering coefficients with
opposite signs. This checks the power of the root on the first physical site. -/
example (b ρ V : ℂ) (hρ : ρ≠0) :
    let u := leftTransfer (fun _ => ρ+ρ⁻¹+V) b
    reflectionA ρ u 1=1-b*ρ+V*ρ ∧ reflectionB ρ u 1=b*ρ-ρ^2-V*ρ := by
  simpa [leftTransfer] using finite_reflection_amplitudes (fun _ => ρ+ρ⁻¹+V) b ρ hρ 1

/-- At the bottom of the d=1 band the unit-circle root is double, but the free face factor has modulus one. -/
example : bulkRelation 1 Complex.I 1 ∧ ‖1-(1-Complex.I)*(1:ℂ)‖=1 := by
  norm_num [bulkRelation,Complex.I_sq]

/-- Static two-layer slab, pinning 3/2, no coupling correction and zero transverse mode.
The free root is 1/4 and the actual round-trip coefficient is 1/256. -/
example : slabRoundTrip (ν:=3/2) (ε:=0) (by norm_num) (by norm_num) (by norm_num) 1 1 0 0 (1/4)=1/256 := by
  norm_num [slabRoundTrip,slabFaceA,slabFaceB,reflectionA,reflectionB,slabTransfer,leftTransfer,normalCoefficient,transverseSymbol,faceCharacter]

/-- Positive-frequency division is absent at z=0. The first term of the
two-layer static off-diagonal Green entry is 5/48. -/
example : finiteMirrorGreen (ν:=3/2) (ε:=0) (by norm_num) (by norm_num) (by norm_num) 1 1 0 0 (1/4) 0 1 1=5/48 := by
  norm_num [finiteMirrorGreen,slabNumerator,slabFaceA,reflectionA,slabTransfer,leftTransfer,scaledTransfer,normalCoefficient,transverseSymbol,faceCharacter]

/-- The Fourier synthesis of a constant at zero transverse displacement has no area gain. -/
example (f : ℂ) : faceModeAverage (0:Face 3) (fun _ => f)=f := by
  norm_num [faceModeAverage,faceCharacter,card_face]

/-- An exactly integrable causal example tests the sign, angular-frequency
Jacobian and value at zero against an independently specified time function. -/
example (x t : ℝ) (hx : 0< x) (ht : 0≤ t) :
    lineIntegral x t (fun y => (1:ℂ)/verticalPoint x y-1/(verticalPoint x y+1))=
    1-Complex.exp (-(t:ℂ)) := by
  let p := fun s : ℝ => Complex.exp (-(s:ℂ))
  let f := fun s : ℝ => 1-p s
  have dp (s : ℝ) : HasDerivAt p (-p s) s := by
    simpa [p] using (Complex.ofRealCLM.hasDerivAt.neg (x:=s)).cexp
  have df (s : ℝ) : HasDerivAt f (p s) s := by simpa using (dp s).const_sub 1
  have pc : Continuous p := continuous_iff_continuousAt.mpr (fun s => (dp s).continuousAt)
  have fc : Continuous f := continuous_const.sub pc
  have p1 (s : ℝ) (hs : 0≤ s) : ‖p s‖≤1 := by simp [p,Complex.norm_exp,hs]
  have f2 (s : ℝ) (hs : 0≤ s) : ‖f s‖≤2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith [p1 s hs])
  have f0 : f 0=0 := by simp [f,p]
  have hi := integrable_vertical_centered hx f0 df dp pc.neg f2 p1 (C:=1) (fun s hs => by simpa using p1 s hs)
  have eq (z : ℂ) (hz : 0< z.re) : timeLaplace z f=1/z-1/(z+1) := by
    have nz : z+1≠0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
    have e := laplace_derivative hz dp pc.neg p1 (B:=1) (fun s hs => by simpa using p1 s hs)
    have pe : timeLaplace z (fun s => -p s)= -timeLaplace z p := by simp [timeLaplace,integral_neg]
    rw [pe,show p 0=1 by simp [p]] at e
    have v : timeLaplace z p=1/(z+1) := (eq_div_iff nz).mpr (by linear_combination e)
    have a := laplace_integrable_of_bounded (q:=fun _ => 1) hz continuous_const (B:=1) (fun _ _ => norm_one.le)
    have b := laplace_integrable_of_bounded hz pc p1
    have g : timeLaplace z f=timeLaplace z (fun _ => 1)-timeLaplace z p := by
      simp only [timeLaplace,f,mul_sub]; exact integral_sub a b
    rw [g,laplace_constant hz,v]
  have id := causal_line_inversion hx fc f0 f2 hi ht
  rw [show (fun y => timeLaplace (verticalPoint x y) f)=(fun y => 1/verticalPoint x y-1/(verticalPoint x y+1)) from funext (fun y => eq _ hx)] at id
  exact id.symm

/-- At d=2 and upper-band midpoint y=2 the right bank selects -i. -/
example :
    Filter.Tendsto (contourSmallRoot 2)
      (nhdsWithin (verticalPoint 0 2) {z : ℂ | z.re≠0 ∧ 0≤ z.re*z.im}) (nhds (-Complex.I)) := by
  have e := (bulk_band_limits (d:=2) (y:=2) (θ:=Real.pi/2) (by norm_num) (by simp) (by norm_num)).1
  have b : lowerRoot (Real.pi/2)= -Complex.I := by apply Complex.ext <;> simp [lowerRoot]
  rwa [b] at e

/-- At the double root 1 the intact finite numerator vanishes,
also at an end site and for every truncation order. -/
example (n M : ℕ) [NeZero M] (k : Face M) (j : Fin (n+1)) (J : ℕ) :
    finiteMirrorGreen (ν:=1) (ε:=0) (by norm_num) (by norm_num) (by norm_num) n M k Complex.I 1 0 j J=0 := by
  simp [finiteMirrorGreen,slabNumerator]

/-- At d=1 the positive lower edge is i and the two roots coalesce at 1. -/
example : Filter.Tendsto (contourSmallRoot 1) (nhdsWithin (verticalPoint 0 1) (offBulkBands 1)) (nhds 1) :=
  bulk_edge_limit (by norm_num) (by norm_num) (by norm_num)
end

noncomputable section

/-- A direct check in the weight of (26). The two vertical integrals have
opposite signs. Their difference is evaluated along the bands in the final check. -/
example {ν B : ℝ} (hν : 0< ν) (hb : 0≤ B) :
    ∃ η E C R : ℝ,0< η ∧ 0< E ∧ 3*E< ν^4 ∧ 0< C ∧ 0< R ∧ R< η ∧
    ∃ J N : ℕ,0< J ∧ ∀ (n M : ℕ) [NeZero M],N≤ n → ∀ (ε : ℝ) (hε : 0≤ ε)
    (_ : ε≤ E) (hs : 3*ε< ν^4) (i j : Site n M) (t r : ℝ),0≤ t → t≤ B*n → 0< r → r≤ R →
    let hg : (0:ℝ)≤1 := by norm_num
    let U := hartreeEnergyRoot n M hν hg hε hs
    let g := fun x y => siteFiniteGreen hν hε hs i j (verticalPoint x y) J/verticalPoint x y
    (1+t)^((7:ℝ)/6) * ‖(positionReading U U⁻¹ t i j:ℂ)-
      (lineIntegral (-η) t (g (-η))-lineIntegral η t (g η)-staticMirrorCircle hν hε hs i j J r t)‖≤ C := by
  obtain ⟨η,E,c,D,K,R,ep,Ep,sm,cp,dp,kp,rp,ri,J,N,jp,est⟩ := physical_hartree_joint_contour hν hb
  obtain ⟨C,p,b⟩ := ballistic_weighted_error hb ep cp dp kp
  refine ⟨η,E,C,R,ep,Ep,sm,p,rp,ri,J,N,jp,?_⟩
  intro n M inst hn ε hε he hs i j t r ht hw hr hR hg U g
  exact b n t _ ht hw (((est n M hn ε hε he hs i j t ht hw).2.2.2 r hr hR).2)

end

/-- Both horizontal sides of the physical inversion rectangle vanish.
The lower side runs in the opposite direction from the upper side. -/
example {n M : ℕ} [NeZero M] {ν ε η t : ℝ} (hν : 0< ν) (hε : 0≤ ε) (hs : 3*ε< ν^4)
    (hp : 0< η) (ht : 0≤ t) (k : Face M) (i j : Fin (n+1)) (J : ℕ) :
    let F := fun (y x : ℝ) => -Complex.exp (verticalPoint x y*t)*
      finiteModeValue hν hε hs k i j J (verticalPoint x y)/verticalPoint x y
    Filter.Tendsto (fun y => ∫ x in η..(-η), F y x) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun y => ∫ x in (-η)..η, F y x) Filter.atBot (nhds 0) := by
  intro F
  have a : -η∈Icc (-η) η := ⟨le_rfl,by linarith⟩
  have b : η∈Icc (-η) η := ⟨by linarith,le_rfl⟩
  constructor
  · apply Metric.tendsto_nhds.mpr; intro δ dp
    obtain ⟨Y,high⟩ := physical_horizontal_edges hν hε hs k i j J hp ht δ dp
    filter_upwards [Filter.eventually_ge_atTop Y] with y hy
    rw [dist_zero_right]; exact (high y (hy.trans (le_abs_self _)) η (-η) b a).2
  · apply Metric.tendsto_nhds.mpr; intro δ dp
    obtain ⟨Y,high⟩ := physical_horizontal_edges hν hε hs k i j J hp ht δ dp
    filter_upwards [Filter.eventually_le_atBot (-Y)] with y hy
    rw [dist_zero_right]
    exact (high y ((show Y≤ -y by linarith).trans (neg_le_abs _)) (-η) η a b).2

noncomputable section

/-- Direct path of (33), with amplitude one and zero length. For every
interior angle the two signs must give cos(tω)/ω² with no extra two. -/
example (θ t ω : ℝ) (hθ : upperRoot θ ^ 2≠1) :
    let g := fun (_ : ℝ) (ρ : ℂ) => ρ/(1-ρ^2)
    angularTerm g t ω ω θ+angularTerm g t ω (-ω) θ=
      (Real.cos (t*ω):ℂ)/(ω:ℂ)^2 := by
  intro g
  have cancel (y : ℝ) : (lowerRoot θ-upperRoot θ)*g y (upperRoot θ)=1 := by
    dsimp only [g]
    rw [←mul_div_assoc,angular_root_factor,div_self (sub_ne_zero.mpr hθ.symm)]
  simp only [angularTerm,cancel,mul_one,vertical_point_parts,Complex.ofReal_zero,zero_add,
    Complex.ofReal_neg,Complex.ofReal_cos,Complex.ofReal_mul,Complex.cos]
  rw [show (ω:ℂ)*Complex.I*t=(t:ℂ)*ω*Complex.I by ring,
      show -(ω:ℂ)*Complex.I*t= -((t:ℂ)*ω)*Complex.I by ring]
  ring

/-- The full physical angular expression has no division by sin θ at either
grazing angle, including an endpoint site and arbitrary reflection order. -/
example {n M : ℕ} [NeZero M] {ν ε : ℝ} (hν : 0< ν) (hε : 0≤ ε) (hs : 3*ε< ν^4)
    (k : Face M) (i j : Fin (n+1)) (J : ℕ) (t θ : ℝ) (hz : Real.sin θ=0) :
    modeCircleDensity hν hε hs k i j J t θ=0 := by
  simp [modeCircleDensity,angularTerm,lower_minus_upper,hz]

/-- Read the approximation in (26)'s original weight, displaying both
frequency signs, the two normalization factors and the finite return sum. -/
example {ν B : ℝ} (hν : 0< ν) (hb : 0≤ B) :
    ∃ E C : ℝ,0< E ∧ 3*E< ν^4 ∧ 0< C ∧ ∃ J N : ℕ,0< J ∧
    ∀ (n M : ℕ) [NeZero M],N≤ n → ∀ (ε : ℝ) (hε : 0≤ ε) (_ : ε≤ E) (hs : 3*ε< ν^4)
      (i j : Site n M) (t : ℝ),0≤ t → t≤ B*n →
    let hg : (0:ℝ)≤1 := by norm_num
    let U := hartreeEnergyRoot n M hν hg hε hs
    let a := fun (k : Face M) (θ : ℝ) =>
      let ω := bandFrequency (slabBulkMass hν hε hs n M k) θ
      roundTripAngularSum hν hε hs k j.1 i.1 J t θ ω ω+
        roundTripAngularSum hν hε hs k j.1 i.1 J t θ ω (-ω)
    (1+t)^((7:ℝ)/6)*‖(positionReading U U⁻¹ t i j:ℂ)-
      ((2*Real.pi:ℝ):ℂ)⁻¹*((∑ k : Face M,faceCharacter k (i.2-j.2)*
        (∫ θ in -Real.pi..Real.pi,a k θ))/(M:ℂ)^2)‖≤ C := by
  obtain ⟨E,C,ep,sm,cp,J,N,jp,h⟩ := weighted_hartree_circle_error hν hb
  refine ⟨E,C,ep,sm,cp,J,N,jp,?_⟩
  intro n M inst hn ε hε he hs i j t ht hw hg U a
  have b := h n M hn ε hε he hs i j t ht hw
  have eq (k : Face M) : modeCircleDensity hν hε hs k j.1 i.1 J t=a k :=
    funext (fun θ => physical_round_trip_angles hν hε hs k j.1 i.1 J t θ)
  unfold siteCircleReading faceModeAverage at b
  simp_rw [eq] at b
  exact b


/-- A single far layer still acts on the normalized wave after a long free flight. -/
example (V : ℕ → ℂ) (q : ℂ) (s m : ℕ) (flat : ∀ r,s≤ r → r< s+m → V r=0) :
    waveTail V q s (m+1)=(1+q*V (s+m),q*V (s+m)) := by
  simp [waveTail,wave_tail_flat V q s m flat]

/-- A same-side pair, with a whole return already included. -/
example :
    let i : Fin 11 := 1
    let j : Fin 11 := 3
    [pathLength i j 1 false false,pathLength i j 1 true false,
      pathLength i j 1 false true,pathLength i j 1 true true]=[22,24,36,38] := by decide

/-- At the center the two once-reflected lengths agree but both terms remain. -/
example :
    let i : Fin 11 := 5
    [pathLength i i 0 false false,pathLength i i 0 true false,
      pathLength i i 0 false true,pathLength i i 0 true true]=[0,10,10,20] := by decide

/-- At either double root the two column contributions cancel without division. -/
example (V : ℕ → ℂ) (b q : ℂ) (nz : q≠0) (edge : q^2=1) (R j : ℕ) :
    columnFactor V b q R j false+columnFactor V b q R j true=0 := by
  have h := split_scaled_column (contrastSymbol V q) V b q nz R j (fun _ _ => rfl)
  rw [pow_mul,edge,one_pow,one_mul,sub_self,zero_mul] at h
  exact h.symm

/-- Check the physical synthesis against the original slit reconstruction,
including the exact transverse phase, area, angular factor and both signs. -/
example {ν ε : ℝ} (hν : 0< ν) (hε : 0≤ ε) (hs : 3*ε< ν^4)
    {n M : ℕ} [NeZero M] (i j : Site n M) (J : ℕ) (t : ℝ) :
    siteCircleReading hν hε hs i j J t=
      ((2*Real.pi:ℝ):ℂ)⁻¹*((∑ k : Face M,faceCharacter k (i.2-j.2)*
        (∫ θ in -Real.pi..Real.pi,
          angularPathSum hν hε hs k j.1 i.1 J t θ 1+
          angularPathSum hν hε hs k j.1 i.1 J t θ (-1)))/(M:ℂ)^2) := by
  rw [site_path_identity,←angular_site_main_eq]
  rfl

/-- A diagonal direction varies the normal angle and both transverse angles
at once. The constants must precede all sizes and derivative orders. -/
example {ν B : ℝ} (hν : 0< ν) (hb : 0≤ B) :
    ∃ E r L : ℝ,0< E ∧ 0< r ∧ 0< L ∧ ∃ N : ℕ,
    ∀ (n M : ℕ) [NeZero M],N≤ n → ∀ (ε : ℝ) (hε : 0≤ ε) (_ : ε≤ E) (hs : 3*ε< ν^4)
      (i j : Fin (n+1)) (θ x y : ℝ) (d : ℕ),
      let f := angularAmplitude (cutMassContrast hν hε hs n M) (physicalMassSq hν hε hs n M)
        (-1) i j 0 true false
      ‖iteratedDeriv d (fun z : ℂ => f (θ+z) (x+z) (y+z)) 0‖≤ d.factorial*pathBound L r 0/r^d := by
  obtain ⟨E,_,r,L,ep,_,_,rp,lp,_,N,_,h⟩ := weighted_angular_paths hν hb
  refine ⟨E,r,L,ep,rp,lp,N,?_⟩
  intro n M inst hn ε hε he hs i j θ x y d
  simpa only [mul_one] using (h n M hn ε hε he hs).2 i j 0 true false (-1) θ x y
    (by simp) (1,1,1) (by simp [Prod.norm_def]) d

/-- A negative frequency wraps to the last grid site, with no area factor left. -/
example (v : ℂ) :
    (∑ k : ZMod 5,ZMod.stdAddChar (-(k*4))*
      (v*Complex.exp ((-1:ℂ)*transverseFrequency k*Complex.I)))/5=v := by
  simpa using grid_selector (4 : ZMod 5) (-1) v

/-- Reversing that frequency does not give the same selector. -/
example (v : ℂ) :
    (∑ k : ZMod 5,ZMod.stdAddChar (-(k*4))*
      (v*Complex.exp (transverseFrequency k*Complex.I)))/5=0 := by
  simpa [show (1 : ZMod 5)≠4 by decide] using grid_selector (4 : ZMod 5) 1 v

/-- At period one every integer is an image of the only grid site. -/
example (j : ℤ) : imageIndex (0 : ZMod 1) j=j := by simp [imageIndex]

/-- The retained box includes the short wrapped displacement on either
side of the origin even with H=0. At the antipode both signs survive. -/
example : imageIndex (7 : ZMod 8) (-1)= -1 ∧ imageIndex (4 : ZMod 8) (-1)= -4 ∧
    imageIndex (4 : ZMod 8) 0=4 ∧ (-1:ℤ)∈nearImages 0 ∧ (0:ℤ)∈nearImages 0 := by decide

/-- Expose every normalization and both negative transverse frequencies. -/
example (f : AngularField) (l m : ℤ) :
    continuousImage f l m=
      ((2:ℂ)*Real.pi)⁻¹*(∫ θ in -Real.pi..Real.pi,
        ((2:ℂ)*Real.pi)⁻¹*(∫ y in (0:ℝ)..2*Real.pi,
          Complex.exp (-(m:ℂ)*y*Complex.I)*
          (((2:ℂ)*Real.pi)⁻¹*(∫ x in (0:ℝ)..2*Real.pi,
            Complex.exp (-(l:ℂ)*x*Complex.I)*f θ x y)))) := by rfl

/-- Check the original readout against the explicitly indexed near images.
The number of translates and returns is chosen before either dimension. -/
example {ν B A : ℝ} (hν : 0< ν) (hb : 0≤ B) (ha : 0≤ A) :
    ∃ E C : ℝ,0< E ∧ 3*E< ν^4 ∧ 0< C ∧ ∃ J H N : ℕ,0< J ∧
    ∀ (n M : ℕ) [NeZero M],N≤ n → (n:ℝ)≤ A*M →
    ∀ (ε : ℝ) (hε : 0≤ ε) (_ : ε≤ E) (hs : 3*ε< ν^4)
      (i j : Site n M) (t : ℝ),0≤ t → t≤ B*n →
      let U := hartreeEnergyRoot n M hν (by norm_num : (0:ℝ)≤1) hε hs
      let x := i.2-j.2
      (1+t)^((7:ℝ)/6)*‖(positionReading U U⁻¹ t i j:ℂ)-
        (∑ v ∈ nearImages H,∑ u ∈ nearImages H,∑ b : WaveIndex J,
          continuousImage (physicalWave hν hε hs i j t b)
            ((x.1.val:ℤ)+M*u) ((x.2.val:ℤ)+M*v))‖≤ C := by
  exact weighted_hartree_images hν hb ha

/-- At zero frequency and zero time all three normalized means must give one. -/
example (m s : ℝ) : scalarKernel m s 0 0=1 := by
  have p : (Real.pi:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
  have avg (a b : ℝ) (h : b-a=2*Real.pi) : angleMean a b (fun _ => 1)=1 := by
    rw [angleMean,intervalIntegral.integral_const,h]
    change (2*(Real.pi:ℂ))⁻¹*(((2*Real.pi:ℝ):ℂ)*1)=1
    push_cast
    field_simp
  simp [scalarKernel,tripleAverage,character3,SlabHeat3D.harmonic,latticePhase,
    avg 0 (2*Real.pi) (by ring),avg (-Real.pi) Real.pi (by ring)]

/-- Time reversal reverses the normal frequency and both transverse ones. -/
example (m t : ℝ) (k l h : ℤ) :
    ‖scalarKernel m 1 t (k,l,h)‖=‖scalarKernel m (-1) t (-k,-l,-h)‖ := by
  simpa using (congrArg norm (scalar_kernel_conj m 1 t (k,l,h))).symm

/-- A one-sided mass window can be prescribed independently of the dimensions. -/
example {ν ε η : ℝ} (hν : 0< ν) (hε : 0≤ ε) (hs : 3*ε< ν^4)
    (he : ε≤ η*ν^2/3) (n M : ℕ) [NeZero M] :
    ν^2≤ physicalMassSq hν hε hs n M ∧ physicalMassSq hν hε hs n M≤ ν^2+η :=
  physical_mass_close hν hε hs he n M

/-- A large component in just the last coordinate suffices for exponential decay. -/
example {A D : ℝ} (ap : 0< A) :
    ∃ R : ℝ,0< R ∧ ∀ m∈Icc A D,∀ t : ℝ,0≤ t → ∀ k l h : ℤ,
      R*t < |(h:ℝ)| → ‖scalarKernel m (-1) t (k,l,h)‖≤ Real.exp (-t) := by
  obtain ⟨R,rp,b⟩ := scalar_outside_velocity (D:=D) ap
  exact ⟨R,rp,fun m hm t ht k l h far => b m hm t ht _ (fun inside => not_lt_of_ge inside.2.2 far)⟩

/-- The unconditional estimate controls every original pair. No lower
threshold on n and no stationary phase hypothesis occur here. -/
example {ν B A : ℝ} (hν : 0< ν) (hb : 0≤ B) (ha : 0≤ A) :
    ∃ R : ℝ,0< R ∧ ∀ η : ℝ,0< η →
    ∃ E C : ℝ,0< E ∧ 3*E< ν^4 ∧ 0< C ∧
    ∀ (n M : ℕ) [NeZero M],(n:ℝ)≤ A*M →
    ∀ (ε : ℝ) (hε : 0≤ ε) (_ : ε≤ E) (hs : 3*ε< ν^4) (t : ℝ),0≤ t → t≤ B*n →
      let U := hartreeEnergyRoot n M hν (by norm_num : (0:ℝ)≤1) hε hs
      let m := physicalMassSq hν hε hs n M
      ∀ i j,(1+t)^((7:ℝ)/6)*|positionReading U U⁻¹ t i j|≤
        C*(1+(1+t)^((7:ℝ)/6)*scalarPeak R m t) := by
  obtain ⟨R,rp,b⟩ := hartree_scalar_peak hν hb ha
  refine ⟨R,rp,?_⟩
  intro η hp
  obtain ⟨E,C,ep,sm,cp,h⟩ := b η hp
  refine ⟨E,C,ep,sm,cp,?_⟩
  intro n M inst size ε hε he hs t ht hw U m i j
  exact (mul_le_mul_of_nonneg_left (position_reading_le_maximum U U⁻¹ t i j)
    (dispersion_weight_pos ht).le).trans (h n M size ε hε he hs t ht hw).2

/-- The only outstanding input in this implication is displayed with
one sign and constant amplitude. It remains a hypothesis. -/
example {ν B A : ℝ} (hν : 0< ν) (hb : 0≤ B) (ha : 0≤ A)
    (h : ∀ R : ℝ,0< R → ∃ η K : ℝ,0< η ∧ 0< K ∧
      ∀ m∈Icc (ν^2) (ν^2+η),∀ t : ℝ,1≤ t → ∀ k : FrequencyTriple,
      boundedVelocity R t k →
        (1+t)^((7:ℝ)/6)*‖tripleAverage (fun z => character3 k z*latticePhase m (-1) t z)‖≤ K) :
    ∃ E C : ℝ,0< E ∧ 3*E< ν^4 ∧ 0< C ∧
    ∀ (n M : ℕ) [NeZero M],(n:ℝ)≤ A*M →
    ∀ (ε : ℝ) (hε : 0≤ ε) (_ : ε≤ E) (hs : 3*ε< ν^4) (t : ℝ),0≤ t → t≤ B*n →
      let U := hartreeEnergyRoot n M hν (by norm_num : (0:ℝ)≤1) hε hs
      positionMaximum U U⁻¹ t≤ C*(1+t)^(-((7:ℝ)/6)) :=
  position_decay_of_local_scalar hν hb ha h

end

section
open SlabHeat3D.Dispersion Filter
open scoped Topology Real

example (m : ℝ) (k : FrequencyTriple) {t : ℝ} (ht : 1≤ t) :
    scalarKernel m (-1) t k = tripleAverage (fun z =>
      Complex.exp (((-t*phase m (k.1/t,k.2.1/t,k.2.2/t) z : ℝ):ℂ)*Complex.I)) :=
  kernel_phase m k (by linarith)

example {m : ℝ} (hm : 0< m) (z : RealTriple) :
    (∀ u d a b, second m z u a * second m z d b = second m z u b * second m z d a) ↔
      Real.cos z.1=0 ∧ Real.cos z.2.1=0 ∧ Real.cos z.2.2=0 :=
  small_rank_iff hm z

/-- Mixed sine signs and a non-unit full squared pinning. -/
example :
    let z : RealTriple := (π/2,-(π/2),π/2)
    let v : RealTriple := (1/Real.sqrt 10,-1/Real.sqrt 10,1/Real.sqrt 10)
    let f := reducedRay 4 v z 1 1
    deriv (deriv (deriv f)) 0 = -12/Real.sqrt 10 := by
  intro z v f
  have hm : (0:ℝ)<4 := by norm_num
  have c : Corner z := by simp [Corner,z]
  have s : Stationary 4 v z := by
    rw [stationary_iff]
    norm_num [wave,latticeEnergy,v,z]
  have e := (reduced_ray_jet hm s ((small_rank_iff hm z).mpr c) 1 1).2.2.deriv
  norm_num [harmonicCubic] at e
  exact e

example {m : ℝ} (hm : 0< m) {v z : RealTriple} (s : Stationary m v z) (h : SmallRank m z) :
    let p := base m v z
    ∃ inv : ChartPoint → ChartPoint, ContDiffAt ℝ ⊤ inv (p,0) ∧
      ∀ᶠ q in 𝓝 ((p,0) : ChartPoint), (inv q).1=q.1 ∧
        ∀ w : RealTriple, w.1=q.1.2.1 →
          phase q.1.1 w (shifted z.1 (inv q))=phase q.1.1 w (graph z.1 q.1)-q.2^2 := by
  obtain ⟨inv,sm,_,_,split⟩ := (corner_split hm s h).2.1
  exact ⟨inv,sm,split.mono fun _ e => e.2⟩

example {m : ℝ} (hm : 0< m) {v z : RealTriple} (s : Stationary m v z) (h : SmallRank m z)
    (x y : ℝ) :
    deriv (deriv (deriv (reducedRay m v z x y))) 0 =
      6*(x^3-3*x*y^2)/Real.sqrt (m+6) :=
  (reduced_ray_jet hm s h x y).2.2.deriv

example {m : ℝ} (hm : 0< m) {v z : RealTriple} (s : Stationary m v z) (h : SmallRank m z) :
    ∀ᶠ q in 𝓝 ((m,v,z.2) : Moving), ∀ x y : ℝ, x^2+y^2=1 →
      0 < |third z q (x,y)|+|third z q (-y,x)| :=
  (uniform_corner_strength hm s h).mono fun _ e x y hu =>
    lt_trans (by positivity) (e x y hu)

end

section
open SlabHeat3D.Dispersion Filter
open scoped Topology

example {z : RealTriple} (hc : Corner z) (y : Direction) :
    freeAngles z (freeInverse z y)=y :=
  (free_coordinates hc).2 y

example {m : ℝ} (hm : 0< m) {v z : RealTriple} (hs : Stationary m v z)
    (hr : SmallRank m z) :
    ∃ inv : ChartPoint → ChartPoint,
      (∀ᶠ q in 𝓝 (((m,v),z) : AngularPoint), toAngles z inv (fromAngles z q)=q) ∧
      ∀ᶠ l in 𝓝 ((((m,v),0),0) : LocalPoint), ∀ t : ℝ,
        Complex.exp (((-t*phase l.1.1.1 l.1.1.2 (toAngles z inv l).2 : ℝ):ℂ)*Complex.I)=
          Complex.exp (((t*l.2^2 : ℝ):ℂ)*Complex.I)*
          Complex.exp (((-t*planar z l.1 : ℝ):ℂ)*Complex.I) := by
  obtain ⟨inv,_,_,_,_,back,fwd⟩ := angular_chart hm hs hr
  refine ⟨inv,back,?_⟩
  filter_upwards [fwd] with l h t
  simpa [planarWave] using angular_wave_factor h.2.2 t (fun _ => 1)

example {m : ℝ} (hm : 0< m) {v z : RealTriple} (hs : Stationary m v z)
    (hr : SmallRank m z) :
    ∃ c, Centered (planar z) (centerScale m) (m,v) c ∧
      ∀ᶠ p in 𝓝 (((m,v),0) : PlanePoint),
        4*|meanCurv (planar z) (centerScale m) (p.1,c p.1)|≤‖p.2-c p.1‖ →
          p.2≠c p.1 → planeDet (planar z) p<0 := by
  have h := actual_cubic_at hm hs hr
  have hn := (center_scale_pos hm).ne'
  obtain ⟨c,hc⟩ := moving_center h hn
  refine ⟨c,hc,?_⟩
  filter_upwards [curvature_regions h hn hc] with p e outer ne
  have k := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ne))
  by_contra! l
  have t := mul_nonneg (sq_nonneg (centerScale m)) l
  linarith only [e.1 outer,k,t]

example {m : ℝ} (hm : 0< m) {v z : RealTriple} (hs : Stationary m v z)
    (hr : SmallRank m z) :
    ∃ c : Control → Direction, ∀ᶠ p in 𝓝 (((m,v),0) : PlanePoint),
      let r := ‖p.2-c p.1‖
      4*|meanCurv (planar z) (centerScale m) (p.1,c p.1)|≤ r →
        ∀ y : Direction, ‖y-p.2‖≤ r/32 →
          r*‖y-p.2‖≤8*‖planeGrad (planar z) (centerScale m) p.1 y-
            planeGrad (planar z) (centerScale m) p.1 p.2‖ := by
  have h := actual_cubic_at hm hs hr
  have hn := (center_scale_pos hm).ne'
  obtain ⟨c,hc⟩ := moving_center h hn
  exact ⟨c,gradient_separation h hn hc⟩

example {m : ℝ} (hm : 0< m) {v z : RealTriple} (hs : Stationary m v z)
    (hr : SmallRank m z) :
    ∃ (c : Control → Direction) (δ K : ℝ), 0< δ ∧ 0< K ∧
      ∀ (u : Control) (t : ℝ), 1≤ t →
      volume (SlowZone (planar z) (centerScale m) c (m,v) δ u 0 t 1)≤
        ENNReal.ofReal (K*(1+1)*t^(-((2:ℝ)/3))) := by
  obtain ⟨c,δ,K,_,hd,hk,area,_⟩ := actual_corner_estimates hm hs hr
  exact ⟨c,δ,K,hd,hk,fun u t ht => area u 0 t 1 (by linarith) zero_le_one⟩

/-- The complement remains in the statement, even when the amplitude
depends on the moving parameters and time. -/
example {m : ℝ} (hm : 0< m) {v z : RealTriple} (hs : Stationary m v z)
    (hr : SmallRank m z) :
    ∃ (c : Control → Direction) (δ K : ℝ), 0< δ ∧ 0< K ∧
      ∀ (u : Control) (t A : ℝ), 1≤ t → 0≤ A →
        ∀ a : Direction → ℂ, (∀ x ∈ patch (m,v) δ u, ‖a x‖≤ A) →
        IntegrableOn (planarWave z u t a) (patch (m,v) δ u) →
        let P := patch (m,v) δ u
        let S := SlowZone (planar z) (centerScale m) c (m,v) δ u 0 t 1
        let g := planarWave z u t a
        ‖(∫ x in P, g x)-(∫ x in P \ S, g x)‖≤ A*(K*(1+1)*t^(-((2:ℝ)/3))) := by
  obtain ⟨c,δ,K,_,hd,hk,_,rem,_⟩ := actual_corner_estimates hm hs hr
  exact ⟨c,δ,K,hd,hk,fun u t A ht ha => rem u 0 t 1 A (by linarith) zero_le_one ha⟩

example {m : ℝ} (hm : 0< m) {v z : RealTriple} (hs : Stationary m v z)
    (hr : SmallRank m z) :
    ∃ (c : Control → Direction) (δ K : ℝ), 0< δ ∧ 0< K ∧
      ∀ (u : Control) (t A : ℝ), 0< t → 0≤ A →
        ∀ S ⊆ outerZone (planar z) (centerScale m) c (m,v) δ u t, ∀ g : Direction → ℂ,
        (∀ x ∈ S, ‖g x‖≤ A/(gradientCost (planar z) (centerScale m) c u 0 t x)^2) →
        ‖∫ x in S, g x‖≤4*A*(K*t^(-((2:ℝ)/3))) := by
  obtain ⟨c,δ,K,_,hd,hk,_,_,weight⟩ := actual_corner_estimates hm hs hr
  exact ⟨c,δ,K,hd,hk,fun u => weight u 0⟩

end

section
open SlabHeat3D.Dispersion Filter
open scoped Topology

example {t : ℝ} (ht : 0< t) :
    t*(coreRadius t)^3=1 ∧ (coreRadius t)^2=t^(-((2:ℝ)/3)) :=
  ⟨core_cube ht,(core_scale ht).2.1⟩

example (F : Direction → ℂ) (hf : ContDiff ℝ 1 F) (hc : HasCompactSupport F) (d : Direction) :
    (∫ x, fderiv ℝ F x d)=0 :=
  (compact_derivative F hf hc d).2

example (o : Direction) {R : ℝ} (hr : 0< R) (x : Direction) :
    (‖x-o‖≤ R → cut o R x=1) ∧ (2*R≤‖x-o‖ → cut o R x=0) :=
  (cut_bounds o hr x).2.2

/-- At the reference parameters the whole planar integral is controlled. -/
example {m : ℝ} (hm : 0< m) {v z : RealTriple} (hs : Stationary m v z)
    (hr : SmallRank m z) :
    ∃ δ K : ℝ, 0< δ ∧ 0< K ∧ ∀ t A : ℝ, 1≤ t → 0≤ A →
      ∀ a, PatchAmplitude (m,v) δ (m,v) A a →
        ‖∫ x, Complex.exp (((-t*planar z ((m,v),x) : ℝ):ℂ)*Complex.I)*a x‖≤
          K*A*t^(-((2:ℝ)/3)) := by
  obtain ⟨δ,K,hd,hk,h⟩ := reference_planar_decay hm hs hr
  exact ⟨δ,K,hd,hk,fun t A ht => h t A (by linarith)⟩

/-- The moving case includes the entire exterior, with one derivative
allowed to grow inversely with the distance to the shifted center. -/
example {m : ℝ} (hm : 0< m) {v z : RealTriple} (hs : Stationary m v z)
    (hr : SmallRank m z) :
    ∃ (c : Control → Direction) (δ K : ℝ), Centered (planar z) (centerScale m) (m,v) c ∧
      0< δ ∧ 0< K ∧ ∀ (u : Control) (t A : ℝ), 0< t → 0≤ A →
      ∀ a, OuterAmplitude (planar z) (centerScale m) c (m,v) δ u t A a →
      ‖∫ x, planarWave z u t a x‖≤ K*A*t^(-((2:ℝ)/3)) :=
  actual_outer_integral hm hs hr

example {m : ℝ} (hm : 0< m) {v z : RealTriple} (hs : Stationary m v z)
    (hr : SmallRank m z) :
    ∃ (c : Control → Direction) (δ K : ℝ), 0< δ ∧ 0< K ∧
      ∀ (u : Control) (t A : ℝ), 0< t → 0≤ A →
        ∀ a, PatchAmplitude (m,v) δ u A a →
          let R := 4*|meanCurv (planar z) (centerScale m) (u,c u)|
          let J := ∫ x, planarWave z u t a x
          (R≤ t^(-((1:ℝ)/3)) → ‖J‖≤ K*A*t^(-((2:ℝ)/3))) ∧
          (t^(-((1:ℝ)/3))< R → 1< t*R^3 ∧ R^2*(t*R^3)^(-((2:ℝ)/3))=t^(-((2:ℝ)/3)) ∧
            ‖J-R^2 • zoomIntegral (planar z) u (c u) R (t*R^3) a‖≤ K*A*t^(-((2:ℝ)/3))) := by
  obtain ⟨c,δ,K,_,hd,hk,_,e⟩ := fixed_box_reduction hm hs hr
  exact ⟨c,δ,K,hd,hk,e⟩

example {m : ℝ} (hm : 0< m) {v z : RealTriple} (hs : Stationary m v z)
    (hr : SmallRank m z) :
    ∃ c : Control → Direction, Centered (planar z) (centerScale m) (m,v) c ∧
      ∀ᶠ u in 𝓝 ((m,v) : Control), 0 < innerRadius (planar z) (centerScale m) c u →
        ∀ y : Direction, ‖y‖≤2 →
          let R := innerRadius (planar z) (centerScale m) c u
          let H := fderiv ℝ (fderiv ℝ (zoomPhase (planar z) u (c u) R)) y
          1/4≤|centerScale m*(H ex ex+H ey ey)| := by
  obtain ⟨c,_,_,hc,_,_,h,_⟩ := fixed_box_reduction hm hs hr
  refine ⟨c,hc,?_⟩
  filter_upwards [h (1/8) (by norm_num)] with u e r y hy
  exact fixed_box_trace (e r) y hy

end

section
open SlabHeat3D.Dispersion Filter
open scoped Topology

/-- Exact scaling, including the extra power in the fourth derivative. -/
example {f : PlanePoint → ℝ} {u : Control} {o y : Direction} {R : ℝ}
    (hf : ContDiffAt ℝ ⊤ f (zoomPoint u o R y)) (hr : 0< R) (d : Direction) :
    let F := zoomPhase f u o R
    let p := zoomPoint u o R y
    tensor3 F y d d d=tensor3 f p (axis d) (axis d) (axis d) ∧
    tensor4 F y d d d d=R*tensor4 f p (axis d) (axis d) (axis d) (axis d) :=
  ⟨zoom_third hf hr d d d,zoom_fourth hf hr d d d d⟩

/-- At zero normal slope, check the fourth derivative of the original
phase restricted to the graph, with no linear correction. -/
example {F : Direction → ℝ} {y e n : Direction} {b : ℝ → ℝ}
    (hf : ContDiffAt ℝ ⊤ F y) (h : NormalLevel F y e n b)
    (hn : hess F y n n≠0) (hz : dir F n y=0) :
    let d := e+deriv b 0 • n
    let φ := fun t => F (levelPath y e n b t)
    deriv (deriv (deriv (deriv φ))) 0=
      tensor4 F y d d d d-3*(tensor3 F y d d n)^2/hess F y n n := by
  have eq : levelPhase F y e n b=fun t => F (levelPath y e n b t) := by
    funext t
    simp [levelPhase,hz]
  simpa only [eq] using (level_at_origin hf h hn).2.2

example {m : ℝ} (hm : 0< m) {v z : RealTriple} (hs : Stationary m v z)
    (hr : SmallRank m z) {c} (hc : Centered (planar z) (centerScale m) (m,v) c)
    {ε : ℝ} (he : 0< ε) :
    ∀ᶠ u in 𝓝 ((m,v) : Control), 0 < innerRadius (planar z) (centerScale m) c u →
      ∀ y : Direction, ‖y‖≤2 →
        JetComparison (zoomPhase (planar z) u (c u) (innerRadius (planar z) (centerScale m) c u))
          (centerScale m) y ε :=
  fixed_box_jets (actual_cubic_at hm hs hr) (center_scale_pos hm) hc he

example {F : Direction → ℝ} {s : ℝ} {V : Set Direction} {e n : Direction} {j : Bool}
    (h : PatchType F s V e n j) (z : Direction) (hz : z ∈ V) :
    1/8≤|s*hess F z n n| ∧ ∃ b : ℝ → ℝ, b 0=0 ∧ ContDiffAt ℝ ⊤ b 0 ∧
      ∀ᶠ t in 𝓝 (0:ℝ), dir F n (z+t • e+b t • n)=dir F n z := by
  obtain ⟨b,g⟩ := h.exists_level z hz
  exact ⟨(h.normal z hz).lower,b,g.zero,g.smooth,g.level⟩

example {F : Direction → ℝ} {s : ℝ} {V : Set Direction} {y e n : Direction} {j : Bool}
    (h : PatchType F s V e n j) {I : Set ℝ} {b : ℝ → ℝ} (hi : IsOpen I)
    (hb : ∀ t ∈ I, ContDiffAt ℝ ⊤ b t) (hv : ∀ t ∈ I, levelPath y e n b t ∈ V)
    (hz : ∀ t ∈ I, dir F n (levelPath y e n b t)=0) :
    let φ := fun t => F (levelPath y e n b t)
    (∀ t ∈ I, 1/16≤|s*deriv (deriv (deriv φ)) t|) ∨
    (∀ t ∈ I, 1/512≤|s*deriv (deriv (deriv (deriv φ))) t|) := by
  have a := stationary_patch h hi hb hv hz
  cases j
  · exact Or.inr a
  · exact Or.inl a

/-- Use exactly the center in the moving remainder. The same finite cover
works for all nearby parameters and all positive times. -/
example {m : ℝ} (hm : 0< m) {v z : RealTriple} (hs : Stationary m v z)
    (hr : SmallRank m z) :
    ∃ (c : Control → Direction) (δ K ρ : ℝ) (J : Finset Direction), 0< δ ∧ 0< K ∧ 0< ρ ∧
      (∀ w : Direction, ‖w‖≤2 → ∃ y ∈ J, ‖w-y‖< ρ/2) ∧
      ∀ᶠ u in 𝓝 ((m,v) : Control),
        ∀ (t A : ℝ), 0< t → 0≤ A → ∀ a, PatchAmplitude (m,v) δ u A a →
          let R := innerRadius (planar z) (centerScale m) c u
          t^(-((1:ℝ)/3))< R →
            ‖(∫ x, planarWave z u t a x)-R^2 • zoomIntegral (planar z) u (c u) R (t*R^3) a‖≤
              K*A*t^(-((2:ℝ)/3)) ∧
            ∀ y ∈ J, ∃ e n j, PatchType (zoomPhase (planar z) u (c u) R)
              (centerScale m) (typePatch y ρ) e n j := by
  obtain ⟨c,δ,K,hc,hd,hk,_,g⟩ := fixed_box_reduction hm hs hr
  obtain ⟨ρ,J,hp,_,cover,h⟩ := fixed_box_type
  refine ⟨c,δ,K,ρ,J,hd,hk,hp,cover,?_⟩
  filter_upwards [h hm hs hr c hc] with u v' t A ht hA a ha R hR
  exact ⟨((g u t A ht hA a ha).2 hR).2.2,v' (lt_trans (by positivity) hR)⟩

end

section
open SlabHeat3D.Dispersion Filter
open scoped Topology

/-- The constants include the two clipped tails at every step. -/
example : oscCost 2=12 ∧ oscCost 3=28 ∧ oscCost 4=60 ∧ oscCost 6=252 := by
  norm_num [oscCost]

example {a b t M : ℝ} {f : ℝ → ℝ} {w : ℝ → ℂ}
    (hab : a≤ b) (hm : 0< M) (ht : 0< t) (h : ∀ x ∈ Icc a b, ContDiffAt ℝ ⊤ f x)
    (l : ∀ x ∈ Icc a b, 1≤ M*|deriv (deriv (deriv (deriv f))) x|)
    (hw : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 w x) :
    ‖∫ x in a..b, Complex.exp (((-t*f x : ℝ):ℂ)*Complex.I)*w x‖≤
      60*M^((1:ℝ)/4)*t^(-((1:ℝ)/4))*(‖w b‖+∫ x in a..b, ‖deriv w x‖) := by
  have k := weighted_oscillation (k := 4) (by decide) hab hm ht h l hw
  norm_num [oscRate,oscCost] at k
  exact k

example {a b c d t A B K L : ℝ} {f g : ℝ → ℝ} {w W : ℝ → ℝ → ℂ}
    (hab : a≤ b) (hcd : c≤ d) (hk : 0≤ K) (hl : 0≤ L)
    (hf : PrimitiveBound a b t K f) (hg : PrimitiveBound c d t L g)
    (h : RectangleAmplitude a b c d A B w W) :
    ‖∫ x in a..b, osc t f x*(∫ y in c..d, osc t g y*w x y)‖≤ K*L*(A+(d-c)*B) :=
  rectangle_bound hab hcd hk hl hf hg h

/-- Arbitrary positive time. This includes r smaller than t to the power
minus one third, with no large-time assumption on that comparison. -/
example {t r M D A B : ℝ} {f : ℝ → ℝ} {w : ℝ → ℂ}
    (ht : 0< t) (hr : 0≤ r) (hm : 0< M) (hd : 0≤ D) (ha : 0≤ A) (hb : 0≤ B)
    (h : StationaryLine f r M D) (a : LineAmplitude w r A B) :
    ‖(∫ x in (-r)..r, carrier t (f x)*w x)-
      (∫ x in (-r)..r, carrier t (deriv (deriv f) 0/2*x^2))*(carrier t (f 0)*w 0)‖≤
      (8*M*(2*A+2*r*B)+2*(B+4*M*(A*D)))*t^(-((2:ℝ)/3)) :=
  stationary_comparison ht hr hm hd ha hb h a

example {t M H K r p : ℝ} (ht : 0< t) (hm : 0< M) (hk : 1≤ M*|K|)
    (hr : 0< r) (hp : 1≤ p) (eq : K*p^2=H) :
    ‖fresnel t H r-p⁻¹ • fresnel t K r‖≤8*M/(t*r) :=
  common_quadratic ht hm hk hr hp eq

example {F : Direction → ℝ} {V : Set Direction} {s a b : ℝ}
    {o e n : Direction} {j : Bool} {g : ℝ → ℝ} (hs : 0< s) (h : OscPatch F s V e n j)
    (seg : LevelSegment F V o e n g 0 a b) {x : ℝ} (hx : x ∈ Icc a b) :
    |deriv g x|≤24 ∧ 1≤8*s*|graphCurv F o e n g x| ∧
    |deriv (graphCurv F o e n g) x|≤26/s :=
  ⟨(graph_curvature hs h seg hx).2.1,(graph_curvature hs h seg hx).2.2.2⟩

example {F : Direction → ℝ} {s t a b l u δ A B ρ : ℝ}
    {y o e n : Direction} {j : Bool} {w : Direction → ℂ}
    (hab : a≤ b) (hlu : l≤ u) (ht : 0< t) (hd : 0< δ)
    (h : OscPatch F s (typePatch y ρ) e n j)
    (inside : ∀ x ∈ Icc a b, ∀ z ∈ Icc l u, o+x • e+z • n ∈ typePatch y ρ)
    (away : ∀ x ∈ Icc a b, ∀ z ∈ Icc l u, δ≤|dir F n (o+x • e+z • n)|)
    (amp : PlaneWeight w A B) :
    ‖∫ x in a..b, ∫ z in l..u, carrier t (F (o+x • e+z • n))*w (o+x • e+z • n)‖≤
      4*(t*δ)⁻¹*(A+(u-l)*B)*(b-a) :=
  (weighted_away_decay hab hlu ht hd h inside away amp).2

/-- Apply the strip estimate to the exact remaining integrand, retaining
the same center, physical time and area factor from the outer reduction. -/
example {m : ℝ} (hm : 0< m) {v z : RealTriple} (hv : Stationary m v z) (hr : SmallRank m z) :
    ∃ (c : Control → Direction) (ρ K : ℝ) (J : Finset Direction),
      Centered (planar z) (centerScale m) (m,v) c ∧ 0< ρ ∧ 0< K ∧
      (∀ p : Direction, ‖p‖≤2 → ∃ y ∈ J, ‖p-y‖< ρ/2) ∧
      ∀ᶠ u in 𝓝 ((m,v) : Control),
        let s := centerScale m
        let R := innerRadius (planar z) s c u
        let F := zoomPhase (planar z) u (c u) R
        0< R → ∀ y ∈ J, ∃ e n j, OscPatch F s (typePatch y ρ) e n j ∧
          ∀ (t a b r A δ : ℝ) (w : Direction → ℂ) (o : Direction) (g : ℝ → ℝ),
            0< t → coreRadius t< R → a≤ b → 0< r → 0≤ A → PatchAmplitude (m,v) δ u A w →
            LevelSegment F (typePatch y ρ) o e n g 0 a b →
            (∀ x ∈ Icc a b, ∀ q ∈ Icc (-r) r, levelPath o e n g x+q • n ∈ typePatch y ρ) →
            ‖R^2 • (∫ x in a..b, ∫ q in (-r)..r,
              let p := levelPath o e n g x+q • n
              carrier (t*R^3) (F p)*(w (c u+R • p)*boxCut p))‖≤
              stripCost s r (b-a) 1 K (25*K)*A*t^(-((2:ℝ)/3)) := by
  obtain ⟨c,_,_,hc,_⟩ := fixed_box_reduction hm hv hr
  obtain ⟨ρ,J,hρ,_,cover,h⟩ := fixed_oscillation_cover
  obtain ⟨K,hk,bound⟩ := original_strip_bound
  refine ⟨c,ρ,K,J,hc,hρ,hk,cover,?_⟩
  filter_upwards [h hm hv hr c hc] with u hu s R F pos y hy
  obtain ⟨e,n,j,p⟩ := (hu pos).2 y hy
  refine ⟨e,n,j,p,?_⟩
  intro t a b r A δ w o g ht big hab pr ha hw seg inside
  exact (bound hm hab pr ht big (hu pos).1 ha hw p seg inside).2

end

section
open SlabHeat3D.Dispersion

/-- The actual two-dimensional phase after elimination. The cutoff can
depend on the control and time, with only first derivatives budgeted. -/
example {m : ℝ} (hm : 0< m) {v z : RealTriple} (hv : Stationary m v z) (hr : SmallRank m z) :
    ∃ δ K : ℝ, 0< δ ∧ 0< K ∧ ∀ (u : Control) (t A : ℝ), 0< t → 0≤ A →
      ∀ a : Direction → ℂ, ContDiff ℝ 1 a → HasCompactSupport a →
        (∀ x ∈ tsupport a, dist (u,x) (((m,v):Control),(0:Direction))< δ) →
        (∀ x ∈ tsupport a, ‖a x‖≤ A) →
        (∀ x ∈ tsupport a, ∀ d, coordinate d → ‖fderiv ℝ a x d‖≤ A) →
        let W := fun x => Complex.exp (((-t*planar z (u,x) : ℝ):ℂ)*Complex.I)*a x
        Integrable W ∧ ‖∫ x, W x‖≤ K*A*t^(-((2:ℝ)/3)) := by
  obtain ⟨δ,K,hd,hk,b⟩ := uniform_planar_decay hm hv hr
  exact ⟨δ,K,hd,hk,fun u t A ht ha a sm cp near size slope =>
    b u t A ht ha a ⟨sm,cp,near,size,slope⟩⟩

/-- The box retains its original cutoff, area and physical time. -/
example {m : ℝ} (hm : 0< m) {v z : RealTriple} (hv : Stationary m v z) (hr : SmallRank m z) :
    ∃ (c : Control → Direction) (δ K : ℝ), Centered (planar z) (centerScale m) (m,v) c ∧
      0< δ ∧ 0< K ∧ ∀ (u : Control) (t A : ℝ), 0< t → 0≤ A →
        ∀ a, PatchAmplitude (m,v) δ u A a →
          let R := innerRadius (planar z) (centerScale m) c u
          coreRadius t< R →
            R^2*‖∫ y, a (c u+R • y)*boxCut y*
              carrier (t*R^3) (planar z (u,c u+R • y)/R^3)‖≤ K*A*t^(-((2:ℝ)/3)) := by
  obtain ⟨c,δ,K,hc,hd,hk,b⟩ := whole_box_decay hm hv hr
  refine ⟨c,δ,K,hc,hd,hk,?_⟩
  intro u t A ht ha a hw R big
  apply (mul_le_mul_of_nonneg_left (b u t A ht ha a hw big) (sq_nonneg R)).trans
  rw [mul_left_comm (R^2),(scaled_time ht big).2]

end

section
open SlabHeat3D.Dispersion
open scoped ContDiff Real

/-- Return all the way to the original three real angles. -/
example {m : ℝ} (hm : 0< m) {v z : RealTriple} (hv : Stationary m v z)
    (hc : Real.cos z.1=0 ∧ Real.cos z.2.1=0 ∧ Real.cos z.2.2=0) :
    ∃ η : ℝ, 0< η ∧ ∀ a : AngularPoint → ℂ, ContDiff ℝ 2 a →
      tsupport a ⊆ Metric.ball ((m,v),z) η →
      ∃ C : ℝ, 0< C ∧ ∀ (u : Control) (t : ℝ), 0< t →
        let f := fun y : RealTriple =>
          Complex.exp (((-t*(Real.sqrt (latticeEnergy u.1 y)-dot3 u.2 y) : ℝ):ℂ)*Complex.I)*a (u,y)
        Integrable f ∧ ‖∫ y, f y‖≤ C*t^(-((7:ℝ)/6)) :=
  rank_one_angle_decay hm hv ((small_rank_iff hm z).mpr hc)

/-- The normalized error is bounded for every integer frequency.
No stationary rank-one point remains in the joint support. -/
example {ν : ℝ} (hν : 0< ν) :
    ∃ (w : AngularPoint → ℂ) (K : ℝ), ContDiff ℝ ∞ w ∧ 0< K ∧
      (∀ m ∈ Icc (ν^2) (ν^2+1), ∀ v z, z ∈ angleCube → Stationary m v z →
        ((m,v),z) ∈ tsupport w → ¬SmallRank m z) ∧
      ∀ m t : ℝ, 1≤ t → ∀ k : FrequencyTriple,
        (1+t)^((7:ℝ)/6)*‖tripleAverage (fun z => character3 k z*latticePhase m (-1) t z)-
          tripleAverage (fun z => carrier t (phase m (speed k t) z)*w ((m,speed k t),z))‖≤ K := by
  obtain ⟨w,K,h,p,b,_⟩ := scalar_without_corners hν
  exact ⟨w,K,h.smooth,p,fun m hm v z hz hv hw hr => h.away ((m,v),z) ⟨hm,hz,hv,hr⟩ hw,b⟩

/-- Check the exact remaining scalar estimate against the original
uncut Hartree position bound. The implication still needs its premise. -/
example {ν B A : ℝ} (hν : 0< ν) (hb : 0≤ B) (ha : 0≤ A) :
    ∃ w, OffCorners (ν^2) (ν^2+1) w ∧ (RemainingDispersion ν w →
    ∃ E C : ℝ,0< E ∧ 3*E< ν^4 ∧ 0< C ∧
    ∀ (n M : ℕ) [NeZero M],(n:ℝ)≤ A*M →
    ∀ (ε : ℝ) (hε : 0≤ ε) (_ : ε≤ E) (hs : 3*ε< ν^4) (t : ℝ),0≤ t → t≤ B*n →
      let U := hartreeEnergyRoot n M hν (by norm_num : (0:ℝ)≤1) hε hs
      positionMaximum U U⁻¹ t≤ C*(1+t)^(-((7:ℝ)/6))) := by
  obtain ⟨w,_,h,_,_,e⟩ := scalar_without_corners hν
  exact ⟨w,h,fun rest => position_decay_of_local_scalar hν hb ha (e.mpr rest)⟩

end

section
open SlabHeat3D.Dispersion
open scoped Real

/-- Use the very same surviving amplitude and the one-sided mass
interval of the normalized scalar kernel reduction. -/
example {ν : ℝ} (hν : 0< ν) :
    ∃ w, OffCorners (ν^2) (ν^2+1) w ∧
      (LocalScalarDispersion ν ↔ RemainingDispersion ν w) ∧
      ∀ m ∈ Icc (ν^2) (ν^2+1), ∀ v z, z ∈ angleCube → ((m,v),z) ∈ tsupport w →
        Stationary m v z → ∃ e d k g n δ M K, RidgeEstimate (m,v) z e d k g n δ M K := by
  obtain ⟨w,_,h,_,_,eq⟩ := scalar_without_corners hν
  exact ⟨w,h,eq,fun _ hm _ _ hz hw hv =>
    h.stationary_estimate (by positivity) hm hz hw hv⟩

/-- Unpack both eliminated directions, the derivative order and the
oscillatory estimate on all subintervals with the original phase sign. -/
example {m : ℝ} (hm : 0< m) {v z : RealTriple} (hv : Stationary m v z)
    (rank : ¬SmallRank m z) :
    ∃ e d k g n δ M K, RegularFrame m z e d k ∧ CriticalGraph (m,v) z e d k g ∧
      2≤ n ∧ n≤6 ∧ 0< δ ∧ 0< M ∧ 0< K ∧
      ∀ u : Control, dist u (m,v)≤ δ →
        let y := fun s => ridgeAngle z e d k g (u,s)
        let f := fun s => Real.sqrt (latticeEnergy u.1 (y s))-dot3 u.2 (y s)
        (∀ s : ℝ, |s|≤ δ → first u.1 u.2 (y s) e=0 ∧ first u.1 u.2 (y s) d=0 ∧
          1≤ M*|iteratedDeriv n f s|) ∧
        ∀ a b t : ℝ, -δ≤ a → a≤ b → b≤ δ → 1≤ t →
          ∀ w : ℝ → ℂ, (∀ s ∈ Icc a b, ContDiffAt ℝ 1 w s) →
            ‖∫ s in a..b, Complex.exp (((-t*f s:ℝ):ℂ)*Complex.I)*w s‖≤
              K*t^(-((1:ℝ)/6))*lineBudget a b w := by
  obtain ⟨e,d,k,g,n,δ,M,K,h⟩ := ridge_estimate hm hv rank
  refine ⟨e,d,k,g,n,δ,M,K,h.frame,h.graph,h.order.1,h.order.2,h.positive.1,
    h.positive.2.1,h.positive.2.2,?_⟩
  intro u hu y f
  refine ⟨?_,h.integral u hu⟩
  intro s hs
  obtain ⟨_,i,j,_,q⟩ := h.local_data u hu s hs
  rw [lineD_eq_iterated] at q
  exact ⟨i,j,q⟩

/-- A two-zero-cosine center with the quadratic cancellation c₃=v₃².
This tests inclusion of the exceptional case, without asserting sharpness. -/
example :
    let m : ℝ := 17/8
    let z : RealTriple := (π/2,π/2,Real.arccos (1/8))
    let v : RealTriple := (Real.sin z.1/wave m z,Real.sin z.2.1/wave m z,Real.sin z.2.2/wave m z)
    Real.cos z.2.2=v.2.2^2 ∧
      ∃ e d k g n δ M K, RidgeEstimate (m,v) z e d k g n δ M K := by
  intro m z v
  have hm : 0< m := by norm_num [m]
  have c : Real.cos z.2.2=1/8 := Real.cos_arccos (by norm_num) (by norm_num)
  have r : ¬SmallRank m z := fun h => by
    have k := ((small_rank_iff hm z).mp h).2.2
    linarith
  refine ⟨?_,ridge_estimate hm ((stationary_iff m v z).mpr rfl) r⟩
  have s := Real.sin_sq_add_cos_sq z.2.2
  rw [c] at s
  change Real.cos z.2.2=(Real.sin z.2.2/wave m z)^2
  rw [c,div_pow,wave_sq hm,latticeEnergy,c]
  have a : Real.cos z.1=0 := Real.cos_pi_div_two
  rw [a,show Real.sin z.2.2^2=63/64 by linarith only [s]]
  norm_num [m]

end

section
open SlabHeat3D.Dispersion
open scoped Real

/-- The center uses the physical group velocity. The moving mass and
velocity are quantified after both the neighborhood and the constant. -/
example {m : ℝ} (hm : 0< m) (z : RealTriple) :
    let W := fun (q : ℝ) (y : RealTriple) =>
      Real.sqrt (q+6-2*Real.cos y.1-2*Real.cos y.2.1-2*Real.cos y.2.2)
    let v := (Real.sin z.1/W m z,Real.sin z.2.1/W m z,Real.sin z.2.2/W m z)
    ∃ η : ℝ, 0< η ∧ ∀ a : AngularPoint → ℂ, ContDiff ℝ 3 a →
      tsupport a ⊆ Metric.ball ((m,v),z) η →
      ∃ C : ℝ, 0< C ∧ ∀ (q : ℝ) (u : RealTriple) (t : ℝ), 0< t →
        let F := fun y : RealTriple =>
          Complex.exp (((-t*(W q y-(u.1*y.1+u.2.1*y.2.1+u.2.2*y.2.2)):ℝ):ℂ)*Complex.I)*a ((q,u),y)
        Integrable F ∧ ‖∫ y, F y‖≤ C*t^(-((7:ℝ)/6)) := by
  intro W v
  obtain ⟨η,p,h⟩ := stationary_angle_decay hm ((stationary_iff m v z).mpr rfl)
  refine ⟨η,p,?_⟩
  intro a ha sub
  obtain ⟨C,k,bound⟩ := h a ha sub
  exact ⟨C,k,fun q u => bound (q,u)⟩

/-- At the cancellation center the full integral has the same bound. -/
example :
    let m : ℝ := 17/8
    let z : RealTriple := (π/2,π/2,Real.arccos (1/8))
    let v : RealTriple := (Real.sin z.1/wave m z,Real.sin z.2.1/wave m z,Real.sin z.2.2/wave m z)
    ∃ η : ℝ, 0< η ∧ ∀ a : AngularPoint → ℂ, ContDiff ℝ 3 a →
      tsupport a ⊆ Metric.ball ((m,v),z) η →
      ∃ C : ℝ, 0< C ∧ ∀ u t, 0< t →
        ‖∫ y, angleWave u t a y‖≤ C*t^(-((7:ℝ)/6)) := by
  intro m z v
  obtain ⟨η,p,h⟩ := stationary_angle_decay (by norm_num [m] : 0< m)
    ((stationary_iff m v z).mpr rfl)
  refine ⟨η,p,?_⟩
  intro a ha sub
  obtain ⟨C,k,bound⟩ := h a ha sub
  exact ⟨C,k,fun u t ht => (bound u t ht).2⟩

/-- A lifted neighborhood across three box faces with mixed curvature.
No restriction to a one-sided part of the neighborhood occurs here. -/
example {m : ℝ} (hm : 0< m) :
    ∃ η : ℝ, 0< η ∧ ∀ a : AngularPoint → ℂ, ContDiff ℝ 3 a →
      tsupport a ⊆ Metric.ball ((m,0),(π,0,0)) η →
      ∃ C : ℝ, 0< C ∧ ∀ u t, 0< t →
        Integrable (angleWave u t a) ∧ ‖∫ y, angleWave u t a y‖≤ C*t^(-((7:ℝ)/6)) := by
  apply stationary_angle_decay hm
  rw [stationary_iff]
  simp [Prod.ext_iff]

end

section
open SlabHeat3D.Dispersion
open scoped Real Interval

/-- R4 (35) for the normalized bare kernel, all integer frequencies,
either time sign, and the full closed interval of squared masses. -/
example {a b : ℝ} (ha : 0< a) :
    ∃ C : ℝ, 0< C ∧ ∀ m ∈ Icc a b, ∀ t : ℝ, 0≤ t → ∀ s : ℝ, (s=1 ∨ s= -1) →
      ∀ k : FrequencyTriple,
        let F := fun z : RealTriple => Complex.exp
          ((((k.1:ℝ)*z.1+(k.2.1:ℝ)*z.2.1+(k.2.2:ℝ)*z.2.2+
            s*Real.sqrt (m+6-2*Real.cos z.1-2*Real.cos z.2.1-2*Real.cos z.2.2)*t:ℝ):ℂ)*Complex.I)
        (1+t)^((7:ℝ)/6)*‖(((2:ℂ)*π)⁻¹)^3*(∫ z in angleCube, F z)‖≤ C := by
  obtain ⟨C,p,h⟩ := scalar_decay (b := b) ha
  refine ⟨C,p,?_⟩
  intro m hm t ht s sign k F
  obtain ⟨u,rfl⟩ : ∃ u, waveSign u=s := by
    rcases sign with rfl|rfl
    · exact ⟨true,rfl⟩
    · exact ⟨false,rfl⟩
  have eq : (fun z => character3 k z*latticePhase m (waveSign u) t z)=F := by
    funext z
    unfold F character3 SlabHeat3D.harmonic latticePhase latticeEnergy
    rw [←Complex.exp_add,←Complex.exp_add,←Complex.exp_add]
    congr 1
    push_cast
    ring
  have c : Continuous F := eq ▸ (continuous_character3 k).mul (continuous_lattice_phase ..)
  have q := h m hm t ht u k
  rw [scalarKernel,eq,triple_cube c] at q
  exact q

/-- R4 (26) in native coordinates. The threshold itself supplies the
inequality required to construct the Hartree root. -/
example {ν B A : ℝ} (hν : 0< ν) (hb : 0≤ B) (ha : 0≤ A) :
    ∃ E C : ℝ, 0< E ∧ 0< C ∧
    ∀ (n M : ℕ) [NeZero M], (n:ℝ)≤ A*M →
    ∀ (ε : ℝ) (hε : 0≤ ε), ε≤ E → ∃ hs : 3*ε< ν^4,
      let U := hartreeEnergyRoot n M hν (by norm_num : (0:ℝ)≤1) hε hs
      let H := physicalHartree n M hν (by norm_num : (0:ℝ)≤1) hε hs
      ∀ t ∈ Icc (0:ℝ) (B*n), ∀ i j : Site n M,
        |(hartreeState U U⁻¹ t (H⁻¹.col i,0)).1 j|≤ C*(1+t)^(-((7:ℝ)/6)) := by
  obtain ⟨E,C,p,k,q,h⟩ := slab_covariance_decay hν hb ha
  refine ⟨E,C,p,q,?_⟩
  intro n M inst aspect ε hε he
  have hs : 3*ε< ν^4 := by linarith
  exact ⟨hs,fun t ht => h n M aspect ε hε he hs t ht.1 ht.2⟩

/-- The signed tensor return uses the original [0,n] interval and
requires symmetry only in the testing matrix. -/
example {ν A : ℝ} (hν : 0< ν) (ha : 0≤ A) :
    ∃ E C : ℝ, 0< E ∧ 3*E< ν^4 ∧ 0< C ∧
    ∀ (n M : ℕ) [NeZero M], (n:ℝ)≤ A*M →
    ∀ (ε : ℝ) (hε : 0≤ ε) (_ : ε≤ E) (hs : 3*ε< ν^4),
      ∀ X Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ, (∀ i j, X i j=X j i) →
        |quadraticTensorPair X (physicalFourthReturn hν (by norm_num : (0:ℝ)≤1) hε hs Y)|≤
          C*(quadraticTensorNorm X*quadraticTensorNorm Y) :=
  slab_return_bound hν ha

/-- R3 (21), right side only. Both signed time differences enter the
nonnegative bubble through their absolute values. -/
example {ν B A D : ℝ} (hν : 0< ν) (hb : 0≤ B) (ha : 0≤ A) :
    ∃ E C : ℝ, 0< E ∧ 3*E< ν^4 ∧ 0< C ∧
    ∀ (n M : ℕ) [NeZero M], 1≤ n → (n:ℝ)≤ A*M →
    ∀ (ε : ℝ) (hε : 0≤ ε) (_ : ε≤ E) (hs : 3*ε< ν^4), ε^2*n≤ D →
    ∀ L : ℝ, 0≤ L → L≤ B*n →
      let U := hartreeEnergyRoot n M hν (by norm_num : (0:ℝ)≤1) hε hs
      let H := physicalHartree n M hν (by norm_num : (0:ℝ)≤1) hε hs
      let b := fun t => Real.sqrt
        ((∑ i : Site n M, ∑ j : Site n M, ((hartreeState U U⁻¹ t (H⁻¹.col i,0)).1 j)^4)/
          (((n:ℝ)+1)*(M:ℝ)^2))
      (162*ε^4*((n:ℝ)+1)/(4*ν^4))*
        (∫ x in -L..L, ∫ y in x..L, (y-x)*b |x| * b |y|)≤ C*(n:ℝ)^(-((1:ℝ)/6)) := by
  obtain ⟨E,C,p,k,q,h⟩ := slab_triangle_decay (D := D) hν hb ha
  refine ⟨E,C,p,k,q,?_⟩
  intro n M inst hn aspect ε hε he hs scale L l r U H b
  have eq : slabBubble U=b := funext (fun t => bubble_native hν hε hs t)
  rw [←eq]
  exact h n M hn aspect ε hε he hs scale L l r

-- Both signs of the physical baths, with independent delays at the two ends.
example {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0< ν) (hg : 0≤ g) (hε : 0≤ ε)
    (hs : 3*ε< ν^4) {r s l k : ℝ} (hr : 0≤ r) (hs' : 0≤ s) (hl : 0≤ l) (hk : 0≤ k)
    (ξ : ℝ) :
    let U := hartreeEnergyRoot n M hν hg hε hs
    let Q := fun t i (o : BathPort M) =>
      (hartreeState U U⁻¹ t (0,Pi.single (heatSite o) 1)).1 i
    let P := fun t i (o : BathPort M) =>
      (hartreeState U U⁻¹ t (0,Pi.single i 1)).2 (heatSite o)
    PairBound (portKernel Q signedPorts r s ξ) (1/(2*ν^2)) ∧
    PairBound (portKernel P signedPorts l k ξ) (1/2) :=
  physical_port_bounds hν hg hε hs signedPorts (signed_ports_bound M) hr hs' hl hk ξ

example {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0< ν) (hg : 0≤ g) (hε : 0≤ ε)
    (hs : 3*ε< ν^4) {T x y d : ℝ} (ht : 0< T) (hx : x≤ d) (hy : d≤ y) :
    let U := hartreeEnergyRoot n M hν hg hε hs
    let f := windowDensity U signedPorts T x y d
    Integrable f outerTimes ∧
      (∫ z, ‖f z‖ ∂outerTimes)≤
        (((n:ℝ)+1)*(M:ℝ)^2)/(4*ν^4)*slabBubble U |x| * slabBubble U |y| :=
  window_integral hν hg hε hs (signed_ports_bound M) ht hx hy

-- Round 1 coefficient and middle window, in the transformed coordinates.
example {ν δ B A D : ℝ} (hν : 0< ν) (hd : 0< δ) (hb : δ≤ B) (ha : 0≤ A) :
    ∃ E C : ℝ, 0< E ∧ 3*E< ν^4 ∧ 0< C ∧
    ∀ (n M : ℕ) [NeZero M], 1≤ n → (n:ℝ)≤ A*M →
    ∀ (ε : ℝ) (hε : 0≤ ε) (_ : ε≤ E) (hs : 3*ε< ν^4), ε^2*n≤ D →
    ∀ z : ℝ, 0< z →
      let U := hartreeEnergyRoot n M hν (by norm_num : (0:ℝ)≤1) hε hs
      let L := B*(n:ℝ)
      ‖∫ v in z*δ*n..z*B*n, ((v*Real.exp (-v):ℝ):ℂ)*
        (((4*(3*ε)^4/(2*(M:ℝ)^2):ℝ):ℂ)*
          (∫ x in -L..L, ∫ y in x..L, ∫ d in x..y,
            ∫ p, windowDensity U signedPorts (v/z) x y d p ∂outerTimes))‖≤
        C*(n:ℝ)^(-((1:ℝ)/6)) := by
  obtain ⟨E,C,p,k,q,h⟩ := middle_cross_decay (D := D) hν (hd.le.trans hb) ha
  refine ⟨E,C,p,k,q,?_⟩
  intro n M inst hn aspect ε hε he hs scale z hz U L
  have np : 0<(n:ℝ) := by exact_mod_cast (show 0< n from hn)
  have eq : 4*(3*ε)^4/(2*(M:ℝ)^2)=162*ε^4/(M:ℝ)^2 := by ring
  simp only [eq]
  exact h n M hn aspect ε hε he hs scale L (mul_nonneg (hd.le.trans hb) np.le) le_rfl
    _ _ z (mul_pos (mul_pos hz hd) np)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hz.le) np.le)
    hz signedPorts (signed_ports_bound M)

-- Read the two propagators and the signed lag covariance directly from
-- the finite slab. The tuple order is (i,i',j,j',sender,receiver).
example {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0< ν) (hg : 0≤ g) (hε : 0≤ ε)
    (hs : 3*ε< ν^4) (u : ℝ) (i k j l : Site n M) (p o : BathPort M) (r t s v : ℝ) :
    let U := hartreeEnergyRoot n M hν hg hε hs
    let K := physicalHartree n M hν hg hε hs
    let R := fun a (b : Site n M) => hartreeState U U⁻¹ a (0,Pi.single b 1)
    let H := fun (a : ℝ) (b c : Site n M) =>
      if a<0 then (hartreeState U U⁻¹ (-a) (K⁻¹.col b,0)).1 c
      else (hartreeState U U⁻¹ a (K⁻¹.col c,0)).1 b
    let F := fun a b (c d : Site n M) =>
      (R (u-b) d).2 (heatSite o)*(R (b-a) c).1 d*(R a (heatSite p)).1 c
    orderedTerm U (i,k,j,l,p,o) u r t s v=
      (if p.1 then -1 else 1)*(if o.1 then -1 else 1)*
        F r t i j*F s v k l*H (r-v) i l ^ 2*H (t-s) j k ^ 2 := by
  intro U K R H F
  have eq (x : ℝ) (b c : Site n M) : lagCov U x b c=H x b c := native_lag_cov hν hg hε hs x b c
  simp only [orderedTerm,eq]
  rfl

-- No lag cutoff in the original two open time triangles.
example {ν δ B A : ℝ} (hν : 0< ν) (hd : 0< δ) (hb : δ≤ B) (ha : 0≤ A) :
    ∃ E C : ℝ, 0< E ∧ 3*E< ν^4 ∧ 0< C ∧
    ∀ (n M : ℕ) [NeZero M], 1≤ n → (n:ℝ)≤ A*M →
    ∀ (ε : ℝ) (hε : 0≤ ε) (_ : ε≤ E) (hs : 3*ε< ν^4) (z : ℝ), 0< z →
      let U := hartreeEnergyRoot n M hν (by norm_num : (0:ℝ)≤1) hε hs
      let G := fun u => 4*(3*ε)^4/(2*(M:ℝ)^2) *
        ∑ w : PairIndex n M, ∫ p in {q : ℝ × ℝ × ℝ × ℝ |
          0< q.1 ∧ q.1< q.2.1 ∧ q.2.1< u ∧ 0< q.2.2.1 ∧ q.2.2.1< q.2.2.2 ∧ q.2.2.2< u},
          orderedTerm U w u p.1 p.2.1 p.2.2.1 p.2.2.2
      |∫ y in z*δ*n..z*B*n, y*Real.exp (-y)*
        (∫ u in Ioo 0 (y/z), (1-u/(y/z))*G u)|≤
          C*(ε^4*((n:ℝ)+1)*(n:ℝ)^((5:ℝ)/6)) := by
  obtain ⟨E,C,p,k,q,h⟩ := ordered_decay hν hd hb ha
  exact ⟨E,C,p,k,q,fun n M _ hn a ε e f s z t => (h n M hn a ε e f s z t).1⟩

-- Round 3 (21) with the closed cutoff, even when b/z exceeds L.
example {n M : ℕ} [NeZero M] {ν g ε a b z L : ℝ} (hν : 0< ν) (hg : 0≤ g) (hε : 0≤ ε)
    (hs : 3*ε< ν^4) (ha : 0< a) (hab : a≤ b) (hz : 0< z) (hl : 0≤ L) :
    let U := hartreeEnergyRoot n M hν hg hε hs
    ‖restrictedMiddle U ε (lagCut (Icc (-L) L ×ˢ Icc (-L) L)) z a b‖≤
      (162*ε^4*((n:ℝ)+1)/(4*ν^4))*
        (∫ x in -L..L, ∫ y in x..L, (y-x)*slabBubble U |x| * slabBubble U |y|) :=
  (restricted_middle_bound hν hg hε hs ha hab hz hl (lag_square_measurable L)
    (Or.inr (Set.Subset.refl _))).2

open Filter in
example {ν δ B A α ℓ : ℝ} (hν : 0< ν) (hd : 0< δ) (hb : δ≤ B)
    (ha : 0≤ A) (hα : 0< α) (hℓ : 0<ℓ)
    (M : ℕ → ℕ) [∀ n, NeZero (M n)] (ε : ℕ → ℝ)
    (aspect : ∀ᶠ n in atTop, (Nat.cast n : ℝ)≤ A*M n) (pos : ∀ᶠ n in atTop, 0≤ ε n)
    (scale : Tendsto (fun n => ε n ^ 2*n) atTop (nhds ℓ)) {η : ℝ} (tol : 0< η) :
    ∀ᶠ n in atTop, ∃ (hε : 0≤ ε n) (hs : 3*ε n< ν^4),
      let U := hartreeEnergyRoot n (M n) hν (by norm_num : (0:ℝ)≤1) hε hs
      let z := α*ε n ^ 2
      |orderedMiddle U (ε n) z (z*δ*n) (z*B*n)|< η := by
  filter_upwards [ordered_vanishes hν hd hb ha hα hℓ id M ε tendsto_id aspect pos scale tol]
    with n h
  obtain ⟨e,s,k⟩ := h
  exact ⟨e,s,k.1⟩

-- The common-field law uses the full end-to-end lag, including the
-- common bath time and the factor two from the two noise amplitudes.
example {n M : ℕ} [NeZero M] {ν g ε s t : ℝ} (hν : 0< ν) (hg : 0≤ g) (he : 0≤ ε)
    (hs : 3*ε< ν^4) (a : 0≤ s) (b : 0≤ t) (i j : Site n M) :
    let U := hartreeEnergyRoot n M hν hg he hs
    let μ := lagFieldLaw (n := n) (M := M) hν hg he hs
    (∫ x, x (s,i)*x (t,j) ∂μ)=
      (oneCoefficientFlow U s (energyPositionRow U⁻¹ i)) ⬝ᵥ
        (oneCoefficientFlow U t (energyPositionRow U⁻¹ j))+
      2*(∫ r in Ioc 0 (min s t), ∑ o : BathPort M,
        qpLeg U (s-r) i (heatSite o)*qpLeg U (t-r) j (heatSite o)) :=
  (field_bath_covariance hν hg he hs a b i j).2

-- A singular four-point block. The centered chi-square fourth moment
-- is 60 times the fourth power of the position variance.
example {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0< ν) (hg : 0≤ g) (he : 0≤ ε)
    (hs : 3*ε< ν^4) (t : ℝ) (i : Site n M) :
    let v := hartreeProfile n M hν hg he hs i
    (∫ x, (x (t,i)^2-v)^4 ∂lagFieldLaw hν hg he hs)=60*v^4 := by
  intro v
  have k := (field_four hν hg he hs (t,i) (t,i) (t,i) (t,i)).2
  simp only [centeredFour,fourCovariances,GaussianReadings.squareMoment,lagKernel,
    sub_self,lag_diagonal hν hg he hs] at k
  have e (y : ℝ) : y^4=y*y*y*y := by ring
  rw [show (fun x : LagPoint n M → ℝ => (x (t,i)^2-v)^4)=
    (fun x => (x (t,i)^2-v)*(x (t,i)^2-v)*(x (t,i)^2-v)*(x (t,i)^2-v)) from funext fun _ => e _]
  unfold v
  rw [k]
  ring

-- Expose all six terms with labelled edges, checking the sign and
-- orientation of both two-track lags independently of orderedTerm.
example {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0< ν) (hg : 0≤ g) (he : 0≤ ε)
    (hs : 3*ε< ν^4) (r t s v : ℝ) (i j k l : Site n M) :
    let U := hartreeEnergyRoot n M hν hg he hs
    let A := lagCov U (r-t) i j
    let B := lagCov U (r-s) i k
    let C := lagCov U (t-s) j k
    let D := lagCov U (r-v) i l
    let E := lagCov U (t-v) j l
    let F := lagCov U (s-v) k l
    fieldKernel hν hg he hs (r,i) (t,j) (s,k) (v,l)=
      4*D^2*C^2+4*A^2*F^2+4*B^2*E^2+
        16*(A*B*E*F+A*C*D*F+B*C*D*E) := by
  rw [field_kernel_eq]
  simp only [fourCovariances,GaussianReadings.squareMoment,lagKernel]
  ring

example {n M : ℕ} [NeZero M] {ν g ε z a b : ℝ} (hν : 0< ν) (hg : 0≤ g) (he : 0≤ ε)
    (hs : 3*ε< ν^4) (ha : 0< a) (hab : a≤ b) (hz : 0< z) :
    let U := hartreeEnergyRoot n M hν hg he hs
    let full := pairedGraph U ε (fun i j k l =>
      ∫ x, centeredFour (fun p : LagPoint n M => hartreeProfile n M hν hg he hs p.2)
        i j k l x ∂lagFieldLaw hν hg he hs)
    graphAverage full z a b-graphAverage (remainingGraph (n := n) (M := M) hν hg he hs) z a b=
      ∫ y in a..b, y*Real.exp (-y)*(∫ t in Ioo 0 (y/z), (1-t/(y/z))*orderedGraph U ε t) :=
  field_middle_difference hν hg he hs ha hab hz

end

section

-- Port labels include the face. Distinct labels have zero cross moment,
-- even when the slab is thin enough for their physical sites to coincide.
example {n M : ℕ} [NeZero M] {ν g ε s t : ℝ} (hν : 0< ν) (hg : 0≤ g) (he : 0≤ ε)
    (hs : 3*ε< ν^4) (a : 0≤ s) (b : 0≤ t) (i j : Site n M) (o p : BathPort M) :
    let U := hartreeEnergyRoot n M hν hg he hs
    (∫ w, (∫ r in (0:ℝ)..s, ppLeg U (s-r) i (heatSite o)*bathPath o w r.toNNReal)*
      (∫ r in (0:ℝ)..t, ppLeg U (t-r) j (heatSite p)*bathPath p w r.toNNReal) ∂bathLaw M)=
      if o=p then ∫ r in Ioc 0 (min s t),
        qpLeg U (s-r) i (heatSite o)*qpLeg U (t-r) j (heatSite p) else 0 :=
  driven_port_pair hν hg he hs i j o p a b

-- All observation times use the same initial vector and the same paths.
example {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0< ν) (hg : 0≤ g) (he : 0≤ ε)
    (hs : 3*ε< ν^4) {ι : Type*} [Fintype ι] (t : ι → ℝ) (ht : ∀ k, 0≤ t k)
    (i : ι → Site n M) :
    let U := hartreeEnergyRoot n M hν hg he hs
    ((energyNormal (SlabCoord (Site n M))).prod (bathLaw M)).map (fun w k =>
      (∑ j, initialReading U (t k) (i k) j*w.1 j)+Real.sqrt 2*
        ∑ o : BathPort M, ∫ r in (0:ℝ)..t k,
          ppLeg U (t k-r) (i k) (heatSite o)*bathPath o w.2 r.toNNReal)=
      (lagFieldLaw (n:=n) (M:=M) hν hg he hs).map (fun x k => x (t k,i k)) :=
  drive_finite_law hν hg he hs (fun k => (t k,i k)) ht

example {n M : ℕ} [NeZero M] (V : Matrix (Site n M) (Site n M) ℝ)
    (w : DriveSample n M) (i : Site n M) :
    Continuous (fun t => driveField V w (t,i)) := drive_continuous V w i

-- Expectation is outside both ordered time integrals and the signed sum.
example {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0< ν) (hg : 0≤ g) (he : 0≤ ε)
    (hs : 3*ε< ν^4) (u : ℝ) :
    let U := hartreeEnergyRoot n M hν hg he hs
    let f := fun w : DriveSample n M =>
      ((3*ε)^2)^2/(2*(M:ℝ)^2) * ∑ v : PairIndex n M,
        ∫ p in trackDomain u, pairedTerm U (fun a b c d =>
          centeredFour (fun k : LagPoint n M => hartreeProfile n M hν hg he hs k.2)
            a b c d (driveField U w)) v (u,p)
    Integrable f (driveLaw n M) ∧
      (∫ w, f w ∂driveLaw n M)-remainingGraph (n:=n) (M:=M) hν hg he hs u=orderedGraph U ε u := by
  intro U f
  refine ⟨path_graph_integrable hν hg he hs u,?_⟩
  change driveGraph (n:=n) (M:=M) hν hg he hs u-_=_
  rw [drive_graph_eq,field_graph_difference]

end

section
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0< ν) (hg : 0≤ g)
  (he : 0≤ ε) (hs : 3*ε< ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "C₀" => hartreeProfile n M hν hg he hs
local notation "K" => hartreeMatrix ν g ε C₀

-- The physical record retains the input increment, including the value at zero.
example (z : PreparedSample n M) {t : ℝ} (ht : 0≤ t) :
    let X := referencePath U z
    let W := fun r => bathKick (n:=n) 0 (faceRecord z.2 false r) (faceRecord z.2 true r)
    X t=z.1+(∫ r in (0:ℝ)..t,
      ((X r).2,fun i => -(K *ᵥ (X r).1) i-friction i*(X r).2 i))+(W t-W 0) :=
  (reference_record hν hg he hs z t).2 t ⟨ht,le_rfl⟩

example :
    referenceGibbs U=volume.withDensity (fun x : Phase n M =>
      ENNReal.ofReal ((U).det*((Real.sqrt (2*Real.pi))⁻¹)^(2*Fintype.card (Site n M))*
        Real.exp (-(x.1 ⬝ᵥ (K *ᵥ x.1)+x.2 ⬝ᵥ x.2)/2))) :=
  reference_density hν hg he hs

-- Simultaneous equality uses a common event for all times and sites.
example :
    ∀ᵐ w ∂driveLaw n M, ∀ t i,
      (referencePath U (physicalSample U w) t).1 i=
        (∑ j, initialReading U t i j*w.1 j)+Real.sqrt 2*
          ∑ o : BathPort M, ∫ r in (0:ℝ)..t,
            ppLeg U (t-r) i (heatSite o)*bathPath o w.2 r.toNNReal :=
  reference_projection_ae hν hg he hs

-- Both legs act on the full nonlinear trajectory, with identical initial data and bath.
example (z : PreparedSample n M) {t : ℝ} (ht : 0≤ t) (i : Site n M) :
    let X := microPath ν g ε 0 z
    let R := referencePath U z
    let F := fun r j => -ε*(((X r).1 j)^3-3*C₀ j*(X r).1 j)
    (X t).1 i=(R t).1 i+(∫ r in (0:ℝ)..t, ∑ j, F r j*qpLeg U (t-r) i j) ∧
    (X t).2 i=(R t).2 i+(∫ r in (0:ℝ)..t, ∑ j, F r j*ppLeg U (t-r) i j) :=
  native_return hν hg he hs z ht i

-- The bath law is unchanged. The full finite-volume partition factor remains.
example (F : PreparedSample n M → ℝ) :
    let μ := (referenceGibbs U).prod (bathLaw M)
    let w := fun z : PreparedSample n M =>
      (partition n M ν g ε*((U).det*((Real.sqrt (2*Real.pi))⁻¹)^(2*Fintype.card (Site n M))))⁻¹ *
        Real.exp (∑ i, ε/4*(6*C₀ i*z.1.1 i^2-z.1.1 i^4))
    (Integrable F (preparedLaw n M ν g ε) ↔ Integrable (fun z => w z*F z) μ) ∧
    (∫ z, F z ∂preparedLaw n M ν g ε)=∫ z, w z*F z ∂μ :=
  prep_transfer hν hg he hs F

end

section
open scoped ContDiff
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0< ν) (hg : 0≤ g) (he : 0≤ ε)
local notation "I" => Site n M
local notation "μ₀" => preparedLaw n M ν g ε

-- Differentiate the entire finite record, with the same bath at every initial point.
example (T : ℝ≥0) (w : BathSample M) :
    ContDiff ℝ ∞ (fun x : Phase n M => physicalRecord hν hg he T (x,w) 0) :=
  initial_flow_smooth hν hg he T w

example (T : ℝ≥0) (w : BathSample M) (b : I) (x : Phase n M) (t : Icc (0:ℝ) (T:ℝ)) :
    let v : Phase n M := (0,Pi.single b 1)
    let X := fun y => physicalRecord hν hg he T (y,w) 0
    let Y := fun y => fderiv ℝ X y v
    let Z := fderiv ℝ Y x v
    let A := fun r => fderiv ℝ (slabDrift ν g ε) (microPath ν g ε 0 (x,w) r)
    Y x t=v+(∫ r in (0:ℝ)..(t:ℝ), A r (extendRecord (Y x) r)) ∧
    Z t=(∫ r in (0:ℝ)..(t:ℝ), A r (extendRecord Z r) -
      (0,fun i => 6*ε*(microPath ν g ε 0 (x,w) r).1 i*
        (extendRecord (Y x) r).1 i*(extendRecord (Y x) r).1 i)) :=
  initial_variations hν hg he w (momentumDirection b) x t

include hν hg he

-- Use ordinary derivatives of a single initial momentum coordinate.
example {t : ℝ} (ht : 0≤ t) (d b : I) (z : PreparedSample n M) :
    let f := fun u => (microPath ν g ε 0 ((z.1.1,Function.update z.1.2 b u),z.2) t).2 d
    ContDiff ℝ ∞ f ∧ deriv f (z.1.2 b)=momentumJ ν g ε t d b z ∧
      deriv (deriv f) (z.1.2 b)=momentumZ ν g ε t d b z :=
  physical_momentum_slice hν hg he ht d b z

example {t : ℝ} (ht : 0≤ t) (d b : I) :
    Integrable (fun z => momentumJ ν g ε t d b z^2) μ₀ ∧
    Integrable (fun z => (microPath ν g ε 0 z t).2 d*momentumZ ν g ε t d b z) μ₀ :=
  variation_moments hν hg he ht d b

-- Round 1 (5) with both port labels, signs and the single transverse area exposed.
example (hn : 0< n) {t : ℝ} (ht : 0≤ t) :
    (∫ x, sigma x.2*equilibriumTransition ν g ε t (fun y => sigma y.2) x
      ∂gibbs n M ν g ε)/(M:ℝ)^2 =
    (∑ b : BathPort M, ∑ d : BathPort M,
      (if b.1 then (-1:ℝ) else 1)*(if d.1 then (-1:ℝ) else 1)*
      (∫ z, (momentumJ ν g ε t (heatSite d) (heatSite b) z)^2+
        (microPath ν g ε 0 z t).2 (heatSite d)*
        momentumZ ν g ε t (heatSite d) (heatSite b) z ∂μ₀))/(2*(M:ℝ)^2) :=
  transition_variation_identity hν hg he hn ht

-- The derivative on the left varies the bath temperatures at fixed Gibbs preparation.
example (hn : 0< n) {T : ℝ≥0} (ht : 0< T) :
    let k := fun t => (1-t/(T:ℝ))*variationCorrelation n M ν g ε t
    IntervalIntegrable k volume 0 T ∧
    deriv (fun a => ∫ z, recordQ ν g ε T (microPath ν g ε a z) ∂μ₀) 0/((M:ℝ)^2*(T:ℝ)) =
      1/2-(∫ t in (0:ℝ)..(T:ℝ), k t) :=
  heat_variation_window hν hg he hn ht

end

section
open scoped Interval
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0< ν) (hg : 0≤ g) (he : 0≤ ε) (hs : 3*ε< ν^4)
local notation "I" => Site n M
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "C₀" => hartreeProfile n M hν hg he hs
local notation "μ₀" => preparedLaw n M ν g ε

example (c : Field n M) (x y : Phase n M) :
    fderiv ℝ (slabDrift ν g ε) x y=referenceDrift (hartreeMatrix ν g ε c) y+
      (0,fun i => (-3*ε)*(x.1 i^2-c i)*y.1 i) :=
  tangent_split ν g ε c x y

-- The deepest input is still the position derivative of the nonlinear path.
example (z : PreparedSample n M) (d b : I) {T : ℝ≥0} {s : ℝ} (ht : s∈Icc 0 (T:ℝ)) :
    let a := actualRate hν hg he hs z
    let Q := legStep (qpLeg U) a
    let P := legStep (ppLeg U) a
    let v := fun r i => qpLeg U r i b
    momentumJ ν g ε s d b z=ppLeg U s d b+P v s d+P (Q v) s d+
      P (Q (Q (fun r => (tangentPath hν hg he z b T r).1))) s d :=
  momentum_iteration hν hg he hs z d b ht

-- Check the order and both ports without using orderedChain on the right.
example (z : PreparedSample n M) {s : ℝ} (ht : 0≤ s) (b d : BathPort M) :
    let q := fun r i => (microPath ν g ε 0 z r).1 i
    secondInsertion U (actualRate hν hg he hs z) (heatSite b) s (heatSite d)=
      (3*ε)^2*∑ i, ∑ j, ∫ r in {p : ℝ × ℝ | 0< p.1 ∧ p.1< p.2 ∧ p.2< s},
        ppLeg U (s-r.2) (heatSite d) j*qpLeg U (r.2-r.1) j i*qpLeg U r.1 i (heatSite b)*
          (q r.1 i^2-C₀ i)*(q r.2 j^2-C₀ j) :=
  ordered_insertion U ε C₀ (actual_field_cont hν hg he z) ht b d

example {s : ℝ} (ht : 0≤ s) :
    let f := fun z : PreparedSample n M =>
      (∑ b : BathPort M, ∑ d : BathPort M, bathParity b*bathParity d*
        (secondInsertion U (actualRate hν hg he hs z) (heatSite b) s (heatSite d))^2)/(2*(M:ℝ)^2)
    Integrable f μ₀ ∧ (∫ z, f z ∂μ₀)=pairedGraph U ε (actualKernel ν g ε C₀) s :=
  actual_square_integral hν hg he U C₀ ht

example {s : ℝ} (ht : 0≤ s) :
    variationCorrelation n M ν g ε s=
      (∫ z, otherPath hν hg he hs s z ∂μ₀)+
      (actualGraph (n:=n) (M:=M) hν hg he hs s-referenceGraph (n:=n) (M:=M) hν hg he hs s)+
      remainingGraph (n:=n) (M:=M) hν hg he hs s+orderedGraph U ε s :=
  physical_graph_split hν hg he hs ht

-- Sign of (7) in the original measured heat, with all other terms kept.
example (hn : 0< n) {a b z : ℝ} (ha : 0< a) (hab : a≤ b) (hz : 0< z) :
    (∫ y in a..b, (y*Real.exp (-y))*
      (deriv (fun d => ∫ w, recordQ ν g ε (y/z).toNNReal (microPath ν g ε d w) ∂μ₀) 0/
        ((M:ℝ)^2*(y/z))))-
    (∫ y in a..b, (y*Real.exp (-y))*(1/2-
      (∫ s in Ioo 0 (y/z), (1-s/(y/z))*retainedCurve (n:=n) (M:=M) hν hg he hs s)))=
    -orderedMiddle U ε z a b :=
  heat_middle_cross hν hg he hs hn ha hab hz

end

section
open scoped Interval
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0< ν) (hg : 0≤ g) (he : 0≤ ε) (hn : 0< n)
local notation "G" => gibbs n M ν g ε
local notation "μ₀" => preparedLaw n M ν g ε
local notation "H" => Lp ℂ 2 G

-- On every subinterval both signs have the same variance cost, with no cutoff.
example (p : Bool) (s t : ℝ≥0) (h : s≤ t) :
    ‖balanceVector (M:=M) hν hg he hn p t-balanceVector (M:=M) hν hg he hn p s‖^2=
      (M:ℝ)^2*((t:ℝ)-s) :=
  balance_distance hν hg he hn p s t h

example (T : ℝ≥0) (w : ℝ → ℝ) (hw : MemLp w 2 (volume.restrict (Ioc 0 (T:ℝ)))) :
    let Y := fun z : PreparedSample n M =>
      ∫ u in Ioc 0 (T:ℝ), w u*sigma (microPath ν g ε 0 z u).2
    MemLp Y 2 μ₀ ∧ (∫ z, Y z^2 ∂μ₀)≤(M:ℝ)^2*(∫ u in Ioc 0 (T:ℝ), w u^2) :=
  weighted_path_source hν hg he hn (T:=T) (Subset.refl _) hw

-- R12 (102) on the conditional transition, with the single factor M.
example {a b : ℝ} (ha : 0≤ a) {w : ℝ → ℝ} (hw : MemLp w 2 (volume.restrict (Ioc a b))) :
    let Y := fun x : Phase n M => ∫ u in Ioc a b, w u*
      (∫ ω, sigma (microPath ν g ε 0 (x,ω) u).2 ∂bathLaw M)
    ∃ h : MemLp Y 2 G, ‖h.toLp Y‖≤(M:ℝ)*‖hw.toLp w‖ :=
  weighted_source_norm hν hg he hn ha hw

example {a b : ℝ} (ha : 0≤ a) {w : ℝ → ℂ} (hw : MemLp w 2 (volume.restrict (Ioc a b))) :
    let Y := fun x : Phase n M => ∫ u in Ioc a b,
      (equilibriumTransition ν g ε u (fun y => sigma y.2) x:ℂ)*w u
    MemLp Y 2 G ∧ (∫ x, ‖Y x‖^2 ∂G)≤(M:ℝ)^2*(∫ u in Ioc a b, ‖w u‖^2) :=
  complex_weighted_source hν hg he hn ha hw

-- Momentum reversal acts on the test. The pairing is complex bilinear.
example {B : ℝ} (hb : 0≤ B) {f : Phase n M → ℂ} (hf : MemLp f 2 G) :
    let V := ((n:ℝ)+1)*(M:ℝ)^2
    let k := fun r => ((n:ℝ)/V) • (∫ x, (equilibriumTransition ν g ε ((n:ℝ)*(B-r))
      (fun y => sigma y.2) x:ℂ)*f (x.1,-x.2) ∂G)
    Continuous k ∧ (∫ r in (0:ℝ)..B, ‖k r‖^2)≤
      (n:ℝ)/((n:ℝ)+1)*((∫ x, ‖f x‖^2 ∂G)/V) :=
  clock_pair_square hν hg he hn hf hb

example {B : ℝ} (hb : 0≤ B) {f : Phase n M → ℂ} (hf : MemLp f 2 G)
    {u v : ℝ → ℂ} (hu : MemLp u 2 (volume.restrict (Ioc 0 B)))
    (hv : MemLp v 2 (volume.restrict (Ioc 0 B))) :
    let k := clockPair ν g ε B f
    ‖(∫ r in (0:ℝ)..B, u r*k r)-(∫ r in (0:ℝ)..B, v r*k r)‖^2≤
      (∫ r in (0:ℝ)..B, ‖u r-v r‖^2)*((∫ x, ‖f x‖^2 ∂G)/(((n:ℝ)+1)*(M:ℝ)^2)) :=
  clock_weight_error hν hg he hn hb hf hu hv

-- R24 (212), first inequality in the continuous representative of H¹.
example {B : ℝ} (hb : 0≤ B) {Z D : ℝ → H} (z : ContinuousOn Z (Icc 0 B))
    (d : MemLp D 2 (volume.restrict (Ioc 0 B)))
    (h : ∀ u v, 0≤ u → u≤ v → v≤ B → (∫ r in u..v, D r)=Z v-Z u) :
    let V := ((n:ℝ)+1)*(M:ℝ)^2
    ‖∫ r in (0:ℝ)..B, ((n:ℝ)/V) • (∫ x,
      (equilibriumTransition ν g ε ((n:ℝ)*(B-r)) (fun y => sigma y.2) x:ℂ)*
        (Z r) (x.1,-x.2) ∂G)‖^2 ≤
      2*(∫ r in (0:ℝ)..B, ‖Z r‖^2/V)+2*B^2*(∫ r in (0:ℝ)..B, ‖D r‖^2/V) :=
  clock_test_bound hν hg he hn hb z d h

end

section
open scoped Interval
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0< ν) (hg : 0≤ g) (he : 0≤ ε) (hn : 0< n)
local notation "G" => gibbs n M ν g ε
local notation "μ₀" => preparedLaw n M ν g ε
local notation "H" => Lp ℂ 2 G

-- The endpoint swap includes t = 0, with both momenta reversed.
example {t : ℝ} (ht : 0≤ t) :
    let X := fun z : PreparedSample n M => microPath ν g ε 0 z t
    IdentDistrib (fun z => (z.1,X z))
      (fun z => (((X z).1,-(X z).2),(z.1.1,-z.1.2))) μ₀ μ₀ :=
  reverse_endpoints hν hg he hn ht

example {t : ℝ} (ht : 0≤ t) {f : Phase n M → ℝ} (m : Measurable f) (i : MemLp f 2 G) :
    (∫ x, equilibriumTransition ν g ε t (fun y => sigma y.2) x*f (x.1,-x.2) ∂G)=
      ∫ z, sigma z.1.2*f (microPath ν g ε 0 z t) ∂μ₀ :=
  reversed_real_pair hν hg he hn m i ht

example : (∫ x, (sigma x.2)^2 ∂G)=(M:ℝ)^2 := gibbs_source_power hν hg he hn

example (t : ℝ) :
    (∫ x, (equilibriumTransition ν g ε t (fun y => sigma y.2) x)^2 ∂G)≤(M:ℝ)^2 :=
  propagated_power_le hν hg he hn t

-- R101 corrects the entire endpoint difference in R24 (212).
example {B : ℝ} (hb : 0≤ B) {Z D W : ℝ → H}
    (z : ContinuousOn Z (Icc 0 B)) (d : ContinuousOn D (Icc 0 B)) (w : ContinuousOn W (Icc 0 B))
    (dz : ∀ r ∈ Ioo 0 B, HasDerivAt Z (D r) r)
    (p : ∀ r ∈ Ioo 0 B, OnGenerator ν g ε (Z r) (W r)) :
    let V := ((n:ℝ)+1)*(M:ℝ)^2
    let R := fun t => equilibriumTransition ν g ε t (fun y : Phase n M => sigma y.2)
    (∫ r in (0:ℝ)..B, ((n:ℝ)/V) • (∫ x,
      (R ((n:ℝ)*(B-r)) x:ℂ)*(D r-(n:ℝ) • W r : H) (x.1,-x.2) ∂G))=
      (n:ℝ) • (V⁻¹ • (∫ x, (sigma x.2:ℂ)*(Z B) (x.1,-x.2) ∂G)-
        V⁻¹ • (∫ x, (R ((n:ℝ)*B) x:ℂ)*(Z 0) (x.1,-x.2) ∂G)) :=
  clock_parts_expanded hν hg he hn hb z d w dz p

example {B : ℝ} (hb : 0< B) {Z D W : ℝ → H}
    (z : ContinuousOn Z (Icc 0 B)) (d : ContinuousOn D (Icc 0 B)) (w : ContinuousOn W (Icc 0 B))
    (dz : ∀ r ∈ Ioo 0 B, HasDerivAt Z (D r) r)
    (p : ∀ r ∈ Ioo 0 B, OnGenerator ν g ε (Z r) (W r)) :
    let V := ((n:ℝ)+1)*(M:ℝ)^2
    let q := fun f : ℝ → H => (∫ r in (0:ℝ)..B, ‖f r‖^2)/V
    ‖∫ r in (0:ℝ)..B, ((n:ℝ)/V) • (∫ x,
      (equilibriumTransition ν g ε ((n:ℝ)*(B-r)) (fun y => sigma y.2) x:ℂ)*
        (W r) (x.1,-x.2) ∂G)‖^2 ≤
      3*(B*q D+2*((2*q Z+2*B^2*q D)/B))/((n:ℝ)+1) :=
  generator_h1_bound hν hg he hn hb z d w dz p

-- The second vector uses the actual zero-bias generator on each profile.
example {ι : Type*} (s : Finset ι) (c : ι → ℂ) {a : ι → Phase n M → ℝ}
    (h : ∀ i, Function.HasTemperateGrowth (a i)) :
    OnGenerator ν g ε (∑ i ∈ s, c i • trialVector hν hg he (h i))
      (∑ i ∈ s, c i • trialVector hν hg he (a:=generator ν g ε 0 (a i))
        (physical_trial_generator_temperate ν g ε 0 (h i))) :=
  trial_on_generator hν hg he s c h

end

section
open scoped Interval InnerProductSpace
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0< ν) (hg : 0≤ g) (he : 0≤ ε) (hn : 0< n)
local notation "Ph" => Phase n M
local notation "G" => gibbs n M ν g ε
local notation "H" => Lp ℂ 2 G
local notation "Pol" => ParityPolynomial (Phase n M)
local notation "v" => realTrial hν hg he
local notation "ι₀" => Complex.ofRealCLM.compLpL 2 G
local notation "Q" => gibbsNextGrade (n:=n) (M:=M) hν hg he
local notation "π₁" => gibbsGradeProjection (n:=n) (M:=M) hν hg he

-- Actual terminal source, with physical momentum reversal.
example (k : ℕ) (x : Lp ℝ 2 G) :
    (∫ y, (sigma y.2:ℂ)*(ι₀ (π₁ (2*k+2) x)) (y.1,-y.2) ∂G)=0 := by
  have e := projected_terminal hν hg he hn k x
  rw [functional_pair] at e
  unfold truePair at e
  rw [true_source_zero hν hg he] at e
  exact e

-- The three projections exhaust the *uncompressed* generator output.
example {d : ℕ} {a : Ph → ℝ} (ha : Pol (d+4) a) (m : v ha.temperate ∈ Q (d+2)) :
    let y := v (physical_generator_degree ν g ε 0 ha).temperate
    trialVector hν hg he (physical_generator_degree ν g ε 0 ha).temperate=
      ι₀ (π₁ d y)+ι₀ (π₁ (d+2) y)+ι₀ (π₁ (d+4) y) :=
  generator_three_blocks hν hg he hn ha m

example {d : ℕ} {a b : Ph → ℝ} (ha : Pol (d+2) a) (hb : Pol d b)
    (m : v ha.temperate ∈ Q d) :
    (∫ x, b x*generator ν g ε 0 a x ∂G)=
      ε*(∫ x, (∑ u : Site n M, (x.1 u)^3*momentumD u b x)*a x ∂G) :=
  generator_descent_pair hν hg he hn ha m hb

example {d : ℕ} {a b : Ph → ℝ} (ha : Pol (d+4) a) (hb : Pol (d+2) b)
    (p : v ha.temperate ∈ Q (d+2)) (q : v hb.temperate ∈ Q d) :
    ⟪v hb.temperate,π₁ d (v (physical_generator_degree ν g ε 0 ha).temperate)⟫_ℝ=
    -⟪v ha.temperate,π₁ (d+2) (v (physical_generator_degree ν g ε 0 hb).temperate)⟫_ℝ :=
  adjacent_blocks_skew hν hg he hn ha hb p q

-- Distinct slot labels may carry the same linear form.
example {j : ℕ} (l : Fin j → Ph →L[ℝ] ℝ) (x : Ph) :
    (∑ u : Site n M, (x.1 u)^3*momentumD u (fun y => ∏ i, l i y) x)=
      ∑ i, ∑ u : Site n M, (x.1 u)^3*l i (0,Pi.single u 1)*
        (∏ r ∈ Finset.univ.erase i, l r x) :=
  congrFun (cubic_insertion_formula Finset.univ l) x

example {d : ℕ} (l : Fin (d+2) → Ph →L[ℝ] ℝ) {a : Ph → ℝ} (ha : Pol (d+2) a)
    (e : v ha.temperate=π₁ d (v (leg_product_degree Finset.univ l).temperate)) :
    ι₀ (π₁ (d+2) (v (physical_generator_degree ν g ε 0 ha).temperate))=
      (-ε) • ι₀ (π₁ (d+2) (v (cubic_insertion_degree Finset.univ l).temperate)) :=
  projected_leg_ascent hν hg he hn Finset.univ l (by simp) ha e

variable {B : ℝ} {k : ℕ}
local notation "Frame" => GradeFrame (n:=n) (M:=M) hν hg he
local notation "N" => (n:ℝ)
local notation "Z" => layerInput hν hg he
local notation "Lo" => layerDown hν hg he
local notation "Mid" => layerSame hν hg he
local notation "Hi" => layerUp hν hg he
local notation "sol" => towerSolution hν hg he
local notation "liftF" => frameLift hν hg he

example (z : GradeCurve (n:=n) (M:=M) hν hg he B k) :
    Z z 0=0 ∧ (∫ x, (sigma x.2:ℂ)*(Z z B) (x.1,-x.2) ∂G)=0 := by
  have e := layer_terminal hν hg he hn z B
  rw [functional_pair] at e
  unfold truePair at e
  rw [true_source_zero hν hg he] at e
  exact ⟨layer_initial hν hg he z,e⟩

example (b : ∀ i, Frame (k+i))
    (D : ∀ i, (Fin (b i).size → ℂ) →L[ℝ] (Fin (b i).size → ℂ))
    (f : ℝ → Fin (b 0).size → ℂ) (hf : Continuous f) (i : ℕ) (t : ℝ) :
    layerSlope hν hg he (sol B b D f hf (i+1)) t=
      N • Hi (sol B b D f hf i) t+towerDrift hν hg he b D f (i+1) t :=
  tower_step hν hg he b D f hf i t

-- R24 (221), with explicit volume, source, last diagonal and signed tail.
set_option maxHeartbeats 800000 in
example (hb : 0≤ B) (m : ℕ) (b : ∀ i, Frame (k+i))
    (D : ∀ i, (Fin (b i).size → ℂ) →L[ℝ] (Fin (b i).size → ℂ))
    (f : ℝ → Fin (b 0).size → ℂ) (hf : Continuous f) :
    let V := (N+1)*(M:ℝ)^2
    let read := fun u : ℝ → H => ∫ r in (0:ℝ)..B, (N/V) • (∫ x,
      (equilibriumTransition ν g ε (N*(B-r)) (fun y => sigma y.2) x:ℂ)*
        (u r) (x.1,-x.2) ∂G)
    let z := sol B b D f hf
    let a := towerDrift hν hg he b D f
    0=read (fun t => liftF (b 0) (f t))-N • read (Lo (z 0))+
      (∑ i ∈ Finset.range m, read (a i-N • Mid (z i)-N • Lo (z (i+1))))+
      read (a m-N • Mid (z m))-(N*ε) • read (layerRaise hν hg he (z m)) :=
  solved_tower_identity hν hg he hn hb m b D f hf

end

section
open scoped Interval InnerProductSpace Matrix
variable {n M d k : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0< ν) (hg : 0≤ g) (he : 0≤ ε) (hn : 0< n)
local notation "Idx" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "G" => gibbs n M ν g ε
local notation "Pol" => ParityPolynomial (Phase n M)
local notation "v" => realTrial hν hg he
local notation "π₁" => gibbsGradeProjection (n:=n) (M:=M) hν hg he
local notation "O" => slotObservable hν hg he
local notation "Y" => complexObservable hν hg he
local notation "N" => (n:ℝ)

-- No factorial multiplies the diagonal polynomial. Every momentum slot contributes once.
example (U : Matrix Idx Idx ℝ) {a : SlotArray J (d+1)} (ha : SlotSymmetric a)
    (i : Idx) (x : Ph) :
    momentumD i (fun y => ∑ t, a t*(∏ r, energyChart U y (t r))) x=
      ((d:ℝ)+1)*∑ t, a (slotCons (.inr i) t)*(∏ r, energyChart U x (t r)) :=
  symmetric_slots_momentum U ha i x

example (U A : Matrix Idx Idx ℝ) (h : A*U=1) (a : SlotArray J (d+1)) (x : Ph) :
    (∑ t, slotRaise A a t*(∏ r, energyChart U x (t r)))=
      -(∑ i : Idx, x.1 i^3*momentumD i (energySlots U a) x) :=
  congrFun (energy_insert_exact U A h a) x

example (U : Matrix Idx Idx ℝ) (a : SlotArray J (2*k+2)) :
    ∃ b : Ph → ℝ, ∃ hb : Pol (2*k) b,
      v ((energy_slots_degree U a).sub hb.pad).temperate=(O U a).val ∧
      ∀ j<2*k+2, ∀ f, Pol j f → (∫ x, f x*(energySlots U a x-b x) ∂G)=0 :=
  energy_observable_realization hν hg he U a

example (U A : Matrix Idx Idx ℝ) (h : A*U=1) (a : SlotArray J (d+2))
    {p : Ph → ℝ} (hp : Pol (d+2) p) (e : v hp.temperate=(O U a).val) :
    π₁ (d+2) (v (physical_generator_degree ν g ε 0 hp).temperate)=
      ε • (O U (slotRaise A a)).val :=
  slot_projected_upper hν hg he hn U A h a hp e

-- The coefficient adjoint carries the ratio (j+2)!/j!.
example (A : Matrix Idx Idx ℝ) {a : SlotArray J (d+1)} {b : SlotArray J (d+3)}
    (ha : SlotSymmetric a) (hb : SlotSymmetric b) :
    ((d+3).factorial:ℝ)*(∑ t, slotRaise A a t*b t)/slabVolume n M=
      ((d+1).factorial:ℝ)*(∑ t, a t*slotAdjoint A b t)/slabVolume n M :=
  slot_metric_adjoint A _ ha hb

example (hs : 3*ε< ν^4) (a : ComplexSlots J (d+1)) :
    let U := hartreeEnergyRoot n M hν hg he hs
    let V := (N+1)*(M:ℝ)^2
    ((d+3).factorial:ℝ)*(∑ t, ‖complexRaise U⁻¹ a t‖^2)/V≤
      (((d:ℝ)+1)^2*(d+2:ℝ)*(d+3:ℝ)/ν^6)*
        (((d+1).factorial:ℝ)*(∑ t, ‖a t‖^2)/V) :=
  physical_complex_raise_bound hν hg he hs a

example (hs : 3*ε< ν^4) (a : ComplexSlots J 2) :
    let U := hartreeEnergyRoot n M hν hg he hs
    complexSlotPower (slabVolume n M) (complexRaise U⁻¹ a)≤
      (48/ν^6)*complexSlotPower (slabVolume n M) a := by
  have e := physical_complex_raise_bound (d:=1) hν hg he hs a
  norm_num at e
  exact e

example (hs : 3*ε< ν^4) (b : SlotArray J (d+3)) :
    let A := (hartreeEnergyRoot n M hν hg he hs)⁻¹
    let V := (N+1)*(M:ℝ)^2
    (∑ t, (slotAdjoint A b t)^2)/V≤
      ((((d:ℝ)+1)*(d+2:ℝ)*(d+3:ℝ))^2/ν^2)*
        ((∑ t, ∑ i : Idx, ∑ z : J, (sameSitePair A b i z t)^2)/V) :=
  physical_slot_return_bound hν hg he hs b

example (U A : Matrix Idx Idx ℝ) (h : A*U=1)
    {a : SlotArray J (d+2)} {b : SlotArray J (d+4)} (ha : SlotSymmetric a) (hb : SlotSymmetric b)
    {p : Ph → ℝ} (hp : Pol (d+4) p) (e : v hp.temperate=(O U b).val) :
    ⟪(O U a).val,π₁ d (v (physical_generator_degree ν g ε 0 hp).temperate)+
      ε • (O U (slotAdjoint A b)).val⟫_ℝ/slabVolume n M=
      ε*(slotGramError hν hg he U a (slotAdjoint A b)-slotGramError hν hg he U (slotRaise A a) b) :=
  slot_descent_error hν hg he hn U A h ha hb hp e

example (U A : Matrix Idx Idx ℝ) (h : A*U=1) (a c : SlotArray J (d+4))
    {p : Ph → ℝ} (hp : Pol (d+4) p) (e : v hp.temperate=(O U a).val) :
    let w := v (physical_generator_degree ν g ε 0 hp).temperate
    ‖w-(O U c).val-ε • (O U (slotRaise A a)).val‖^2=
      ‖π₁ d w‖^2+‖π₁ (d+2) w-(O U c).val‖^2 :=
  slot_residual_square hν hg he hn U A h a c hp e

example (b : GradeFrame (n:=n) (M:=M) hν hg he k) (c : GradeFrame hν hg he (k+1) (n:=n) (M:=M))
    (U A : Matrix Idx Idx ℝ) (h : A*U=1) (a : ComplexSlots J (2*k+4)) :
    frameAscent hν hg he b c (complexCoordinates hν hg he b U a)=
      ε • complexCoordinates hν hg he c U (complexRaise A a) :=
  complex_frame_ascent hν hg he hn b c U A h a

-- The coefficient system itself now drives the original nonlinear clock.
set_option maxHeartbeats 900000 in
example (hs : 3*ε< ν^4) {B : ℝ} (hb : 0≤ B) (m : ℕ)
    (D : ∀ i, SlotLevel n M k i →L[ℝ] SlotLevel n M k i)
    (f : ℝ → SlotLevel n M k 0) (hf : Continuous f) :
    let U := hartreeEnergyRoot n M hν hg he hs
    let A := U⁻¹
    let z := slotTower hν hg he B U A D f hf
    let a := fun i t => Y U (D i (slotState A ε D f i t))
    let read := fun u : ℝ → Lp ℂ 2 G => ∫ r in (0:ℝ)..B,
      (N/((N+1)*(M:ℝ)^2)) • (∫ x, (equilibriumTransition ν g ε (N*(B-r))
        (fun y => sigma y.2) x:ℂ)*(u r) (x.1,-x.2) ∂G)
    0=read (fun t => Y U (f t))-N • read (layerDown hν hg he (z 0))+
      (∑ i ∈ Finset.range m, read (a i-N • layerSame hν hg he (z i)-
        N • layerDown hν hg he (z (i+1))))+
      read (a m-N • layerSame hν hg he (z m))-
      (N*ε) • read (fun t => Y U (complexRaise A (slotState A ε D f m t))) :=
  physical_slot_identity hν hg he hn hs hb m D f hf

end

section
open scoped Real InnerProductSpace Matrix
variable {n M d : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0< ν) (hg : 0≤ g) (he : 0≤ ε)
local notation "Idx" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "Pol" => ParityPolynomial (Phase n M)
local notation "v" => realTrial hν hg he
local notation "π₁" => gibbsGradeProjection (n:=n) (M:=M) hν hg he
local notation "O" => slotObservable hν hg he
local notation "V" => slabVolume n M

example (U A : Matrix Idx Idx ℝ) (h : A*U=1) {f : Ph → ℝ} (hf : Pol (d+2) f) :
    ∃ a : SlotArray J (d+2), ∃ r, Pol d r ∧
      ∀ x,f x=(∑ t,a t*(∏ k,energyChart U x (t k)))+r x :=
  energy_top_expansion U A h hf

example (hs : 3*ε< ν^4) (x : gibbsNextGrade (n:=n) (M:=M) hν hg he d) :
    ∃! a : SlotArray J (d+2), SlotSymmetric a ∧ O (hartreeEnergyRoot n M hν hg he hs) a=x :=
  physical_unique_grade_array hν hg he hs x

example (U A : Matrix Idx Idx ℝ) (h : U*A=1)
    {a : SlotArray J (d+2)} (ha : SlotSymmetric a) (p : a≠0) :
    0<⟪(O U a).val,(O U a).val⟫_ℝ/((n+1:ℝ)*(M:ℝ)^2) :=
  slot_grade_positive hν hg he U A h ha p

example (U : Matrix Idx Idx ℝ) (i : Idx) {b : SlotArray J (d+3)}
    (hb : SlotSymmetric b) {f : Ph → ℝ} (hf : Pol (d+3) f) (e : v hf.temperate=(O U b).val) :
    v (hf.derivative (momentumDirection i)).temperate=
      (((d+2:ℕ):ℝ)+1) • (O U (fun t => b (slotCons (.inr i) t))).val :=
  slot_momentum_lowering hν hg he U i hb hf e

example (U : Matrix Idx Idx ℝ) (i : Idx) (a : SlotArray J (d+2))
    {b : SlotArray J (d+3)} (hb : SlotSymmetric b) :
    slotGramError hν hg he U (momentumHead i a) b=
      (((d+2:ℕ):ℝ)+1)*slotGramError hν hg he U a (momentumSlice i b) :=
  momentum_gram_error_step hν hg he U i a hb

-- The second array may contain arbitrary position legs.
example (U : Matrix Idx Idx ℝ) {a b : SlotArray J (d+2)}
    (ha : ∀ t,a t≠0 → ∀ r,∃ i,t r=Sum.inr i) (hb : SlotSymmetric b) :
    ⟪(O U a).val,(O U b).val⟫_ℝ/V=((d+2).factorial:ℝ)*(∑ t,a t*b t)/V :=
  sub_eq_zero.mp (pure_momentum_gram hν hg he U ha hb)

example (U : Matrix Idx Idx ℝ) {a : SlotArray J (d+2)}
    (ha : ∀ t,a t≠0 → ∀ r,∃ i,t r=Sum.inr i) (s : SlotSymmetric a) :
    ‖(O U a).val‖/√V=√(((d+2).factorial:ℝ)*(∑ t,(a t)^2)/V) := by
  have w := pure_momentum_isometry hν hg he U ha s
  rw [slotSize,slot_metric_self] at w
  exact w

example (hn : 0< n) (U A : Matrix Idx Idx ℝ) (h : A*U=1)
    {b : SlotArray J (d+4)} (hb : ∀ t,b t≠0 → ∀ r,∃ i,t r=Sum.inr i)
    {p : Ph → ℝ} (hp : Pol (d+4) p) (e : v hp.temperate=(O U b).val) :
    π₁ d (v (physical_generator_degree ν g ε 0 hp).temperate)=0 :=
  pure_momentum_down_zero hν hg he hn U A h hb hp e

variable (hs : 3*ε< ν^4) (hn : 0< n)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "A" => (U)⁻¹

example {b : SlotArray J (d+4)} (hb : SlotSymmetric b)
    {p : Ph → ℝ} (hp : Pol (d+4) p) (e : v hp.temperate=(O U b).val)
    {C : ℝ} (hc : 0≤ C)
    (lower : ∀ a : SlotArray J (d+2), SlotSymmetric a → slotSize V a≤2*‖(O U a).val‖/√V)
    (high : ∀ a : SlotArray J (d+2), SlotSymmetric a →
      |slotGramError hν hg he U (slotRaise A a) b|≤ C*ε*slotSize V (slotRaise A a)*slotSize V b) :
    ‖π₁ d (v (physical_generator_degree ν g ε 0 hp).temperate)‖/√V≤
      2*pairCost ν (d+1)*ε*√(sameSiteSq A b/V)+2*C*raiseCost ν (d+1)*ε^2*slotSize V b :=
  physical_downward_size hν hg he hs hn hb hp e hc
    (fun a ha => by rw [volumeNorm,←mul_div_assoc]; exact lower a ha) high

example {b : SlotArray J (d+4)} (hb : SlotSymmetric b)
    {p : Ph → ℝ} (hp : Pol (d+4) p) (e : v hp.temperate=(O U b).val)
    {C D : ℝ} (hc : 0≤ C) (hd : 0≤ D) (small : D*ε≤1/2)
    (low : SlotGramBound hν hg he U d (D*ε)) (high : SlotGramBound hν hg he U (d+2) (C*ε)) :
    let w := v (physical_generator_degree ν g ε 0 hp).temperate
    ‖π₁ d w+ε • (O U (slotAdjoint A b)).val‖/√V≤
      2*(C+D)*raiseCost ν (d+1)*ε^2*slotSize V b :=
  physical_adjoint_second_order hν hg he hs hn hb hp e hc hd small low high

example {b : SlotArray J (d+4)} (hb : SlotSymmetric b)
    {p : Ph → ℝ} (hp : Pol (d+4) p) (e : v hp.temperate=(O U b).val)
    {C D : ℝ} (hc : 0≤ C) (small : D≤1/2)
    (low : SlotGramBound hν hg he U d D) (high : SlotGramBound hν hg he U (d+2) (C*ε))
    (c : SlotArray J (d+4)) :
    let w := v (physical_generator_degree ν g ε 0 hp).temperate
    (‖w-(O U c).val-ε • (O U (slotRaise A b)).val‖/√V)^2≤
      (2*pairCost ν (d+1)*ε*√(sameSiteSq A b/V)+2*C*raiseCost ν (d+1)*ε^2*slotSize V b)^2+
      (‖π₁ (d+2) w-(O U c).val‖/√V)^2 :=
  physical_residual_estimate hν hg he hs hn hb hp e hc small low high c

end

section
open scoped Real InnerProductSpace Matrix
variable {n M d : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0< ν) (hg : 0≤ g) (he : 0≤ ε)
local notation "Idx" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "Conf" => Field n M
local notation "μq" => slabPositions n M ν g ε
local notation "V" => slabVolume n M
local notation "Y" => gradeValue hν hg he
local notation "O" => slotObservable hν hg he
local notation "v" => realTrial hν hg he
local notation "π₁" => gibbsGradeProjection (n:=n) (M:=M) hν hg he

-- Each selected momentum leg is counted once, even for repeated labels.
example (w : ℕ → ℝ) {a : SlotArray J (d+1)} (ha : SlotSymmetric a) :
    (∑ t,w (momentumCount t)*(a t)^2)=w 0*slotSq (positionPart a)+
      ((d:ℝ)+1)*∑ i : Idx,∑ t,w (momentumCount t+1)/((momentumCount t:ℝ)+1)*
        (a (slotCons (.inr i) t))^2 :=
  count_square_split w ha

example (U : Matrix Idx Idx ℝ) {a b : SlotArray J (d+1)}
    (hb : SlotSymmetric b) (pb : PositionOnly b) (pa : positionPart a=0) :
    ⟪Y U d a,Y U d b⟫_ℝ=0 :=
  gram_no_position_cross hν hg he U hb pb pa

example (U : Matrix Idx Idx ℝ) {δ : ℝ} (hd : 0≤ δ)
    (p : ∀ k≤ d,PositionGramBound hν hg he U k δ)
    {a : SlotArray J (d+1)} (ha : SlotSymmetric a) (m : ℕ) :
    countSquare (fun k => if k=m then 1 else 0) (gramDefect hν hg he U d a)≤
      δ^2*countSquare (fun k => if k=m then 1 else 0) a :=
  gram_sector_square hν hg he hd p ha _ (fun _ => by split <;> norm_num)

example (A : Matrix Idx Idx ℝ) (i : Idx) (b : SlotArray J (d+1)) (t : Fin d → J) :
    pairAction A b (slotCons (.inr i) t)=pairAction A (momentumSlice i b) t :=
  pair_action_slice A b i t

-- Four legs give six unordered choices, with all untouched labels retained.
example (A : Matrix Idx Idx ℝ) {a b : SlotArray J 4} (ha : SlotSymmetric a) (hb : SlotSymmetric b) :
    (∑ t,a t*pairAction A b t)=6*(∑ t,∑ i,pairRead A a t i*pairRead A b t i) := by
  have e := pair_action_form (d:=2) A ha hb
  norm_num at e
  exact e

example (A : Matrix Idx Idx ℝ) {a : SlotArray J (d+3)} (ha : SlotSymmetric a) :
    slotPair a (pairAction A a)=
      (((((d+1:ℕ):ℝ)+2)*(((d+1:ℕ):ℝ)+1))/2)*sameSiteSq A a := by
  rw [pair_action_form A ha ha]
  simp only [←sq,pair_read_same_site]

include hν hg he in
example (U : Matrix Idx Idx ℝ) {a : SlotArray J (d+1)} (ha : SlotSymmetric a) (pa : PositionOnly a) :
    ∃! f,PositionNormal ν g ε U d a f := by
  obtain ⟨f,p,_⟩ := position_normal_exists hν hg he U ha pa
  exact ⟨f,p,fun _ q => position_normal_unique hν hg he U q p⟩

example (U : Matrix Idx Idx ℝ) {a b : SlotArray J (d+1)}
    (ha : SlotSymmetric a) (hb : SlotSymmetric b) (pa : PositionOnly a) (pb : PositionOnly b)
    {f r : Conf → ℝ} (p : PositionNormal ν g ε U d a f) (s : PositionNormal ν g ε U d b r) :
    ⟪Y U d a,Y U d b⟫_ℝ=∫ q,f q*r q ∂μq :=
  position_law_gram hν hg he U ha hb pa pb p s

include hν hg he in
example (U : Matrix Idx Idx ℝ) {a : SlotArray J (d+2)} {f : Conf → ℝ}
    (p : PositionNormal ν g ε U (d+1) a f) :
    IsLeast {c : ℝ | ∃ r : Conf → ℝ,ParityPolynomial Conf d (fun q => positionTop U a q-r q) ∧
      c=(∫ q,(r q)^2 ∂μq)/((n+1:ℝ)*(M:ℝ)^2)}
      ((∫ q,(f q)^2 ∂μq)/V) :=
  position_trial_minimum hν hg he p

example (U A : Matrix Idx Idx ℝ) {δ : ℝ} (hd : 0≤ δ) :
    (∀ k≤ d,PositionTrialBounds ν g ε U A k 0 δ) ↔
    ∀ k≤ d,∀ a b : SlotArray J (k+1),SlotSymmetric a → SlotSymmetric b →
      |⟪Y U k a,Y U k b⟫_ℝ/V-((k+1).factorial:ℝ)*(∑ t,a t*b t)/V|≤
        δ*slotSize V a*slotSize V b :=
  full_gram_iff_trials hν hg he U A hd

example (U A : Matrix Idx Idx ℝ) {C : ℝ} (hc : 0≤ C) :
    (∀ k≤ d,PositionTrialBounds ν g ε U A k (3*ε) (C*ε^2)) ↔
    ∀ k≤ d,∀ a b : SlotArray J (k+1),SlotSymmetric a → SlotSymmetric b →
      |⟪Y U k a,Y U k b⟫_ℝ/V-slotMetric V a b+3*ε*slotMetric V a (pairAction A b)|≤
        C*ε^2*slotSize V a*slotSize V b :=
  full_expansion_iff_trials hν hg he U A (by positivity)

variable (hs : 3*ε< ν^4) (hn : 0< n)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "A" => (U)⁻¹

example {a b : SlotArray J (d+2)} (ha : SlotSymmetric a) (hb : SlotSymmetric b) :
    |slotMetric V a (pairAction A b)|≤
      ((((d:ℝ)+2)*((d:ℝ)+1)/2)*(1/ν^2)^2)*slotSize V a*slotSize V b :=
  physical_pair_metric hν hg he hs ha hb

example {b : SlotArray J (d+4)} (hb : SlotSymmetric b)
    {p : Ph → ℝ} (hp : ParityPolynomial Ph (d+4) p) (e : v hp.temperate=(O U b).val)
    {C : ℝ} (hc : 0≤ C) (bounds : ∀ k≤ d+3,PositionTrialBounds ν g ε U A k 0 (C*ε))
    (small : C*ε≤1/2) :
    ‖π₁ d (v (physical_generator_degree ν g ε 0 hp).temperate)‖/√V≤
      2*pairCost ν (d+1)*ε*√(sameSiteSq A b/V)+2*C*raiseCost ν (d+1)*ε^2*slotSize V b :=
  trial_downward_size hν hg he hs hn hb hp e hc bounds small

example {b : SlotArray J (d+4)} (hb : SlotSymmetric b)
    {p : Ph → ℝ} (hp : ParityPolynomial Ph (d+4) p) (e : v hp.temperate=(O U b).val)
    {C : ℝ} (hc : 0≤ C) (bounds : ∀ k≤ d+3,PositionTrialBounds ν g ε U A k (3*ε) (C*ε^2))
    (small : (C*ε+3*pairPrice ν d)*ε≤1/2) (c : SlotArray J (d+4)) :
    let w := v (physical_generator_degree ν g ε 0 hp).temperate
    (‖w-(O U c).val-ε • (O U (slotRaise A b)).val‖/√V)^2≤
      (2*pairCost ν (d+1)*ε*√(sameSiteSq A b/V)+
        2*(C*ε+3*pairPrice ν (d+2))*raiseCost ν (d+1)*ε^2*slotSize V b)^2+
      (‖π₁ (d+2) w-(O U c).val‖/√V)^2 :=
  trial_residual_estimate hν hg he hs hn hb hp e hc bounds small c

end

section
open scoped Real InnerProductSpace Matrix
variable {n M d : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0< ν) (hg : 0≤ g) (he : 0≤ ε)
local notation "Idx" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "Conf" => Field n M
local notation "V" => slabVolume n M
local notation "G" => gibbs n M ν g ε
local notation "K" => hartreeMatrix ν g 0 (0 : Field n M)
local notation "Y" => gradeValue hν hg he

-- The sign comparison takes place inside the genuine slab law.
example (i j : Idx) : 0≤∫ x : Ph,x.1 i*x.1 j*(x.1 i^2-x.1 j^2)^2 ∂G :=
  gibbs_radial_pair hν hg he i j (fun a b => (a-b)^2) (fun _ _ => sq_nonneg _) (by fun_prop)

example (i : Idx) : (∑ j,K⁻¹ i j)=1/ν^2 := bare_green_mass hν hg i

example (i j : Idx) : (∫ x : Ph,x.1 i^5*x.1 j^1 ∂G)≤15/ν^4*K⁻¹ i j :=
  (small_odd_green hν hg he i j).2.2.2

example (c : Conf) (hc : ∀ i,0≤ c i ∧ c i≤1/ν^2) (i j : Idx) :
    |∫ x : Ph,(x.1 i^3-3*c i*x.1 i)*(x.1 j^3-3*c j*x.1 j) ∂G|≤24/ν^4*K⁻¹ i j :=
  centered_cubic_green hν hg he c hc i j

example (c z : Conf) (hc : ∀ i,0≤ c i ∧ c i≤1/ν^2) :
    (∫ x : Ph,(∑ i,z i*(x.1 i^3-3*c i*x.1 i))^2 ∂G)≤24/ν^6*∑ i,z i^2 :=
  cubic_direction_square hν hg he c z hc

example (c z : Conf) :
    (∫ x : Ph,((hartreeMatrix ν g ε c *ᵥ z) ⬝ᵥ x.1)^2 ∂G)-
      (hartreeMatrix ν g ε c *ᵥ z) ⬝ᵥ z =
    ε^2*(∫ x : Ph,(∑ i,z i*(x.1 i^3-3*c i*x.1 i))^2 ∂G)-
      3*ε*∑ i,z i^2*((∫ x : Ph,x.1 i^2 ∂G)-c i) :=
  position_score_cancellation hν hg he c z

variable (hs : 3*ε< ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs

example (i : Idx) :
    |(∫ x : Ph,x.1 i^2 ∂G)-hartreeProfile n M hν hg he hs i|≤
      (24/(ν^4*(ν^4-3*ε)))*ε^2/ν^2 :=
  physical_position_diagonal hν hg he hs i

example (y : Conf) :
    |(∫ x : Ph,(y ⬝ᵥ (U *ᵥ x.1))^2 ∂G)-(∑ i,y i^2)|≤
      (24/(ν^4*(ν^4-3*ε)))*ε^2*(∑ i,y i^2) :=
  physical_linear_position hν hg he hs y

example (h : 3*ε≤ ν^4/2) (A : Matrix Idx Idx ℝ) (κ : ℝ) :
    PositionTrialBounds ν g ε U A 0 κ (48/ν^8*ε^2) :=
  linear_position_trial hν hg he hs A κ
    (mul_le_mul_of_nonneg_right (linear_gram_cost_half hν hs h) (sq_nonneg ε))

example (a b : SlotArray J (d+1)) (hb : SlotSymmetric b)
    (p : ∀ t,momentumCount t< d → b t=0) :
    |⟪Y U d a,Y U d b⟫_ℝ/V-slotMetric V a b|≤
      (24/(ν^4*(ν^4-3*ε)))*ε^2*slotSize V a*slotSize V b :=
  single_position_gram hν hg he hs a b hb p

example (a b : SlotArray J (d+1)) (hb : SlotSymmetric b)
    (p : ∀ t,momentumCount t< d → b t=0) :
    |⟪Y U d a,Y U d b⟫_ℝ/V-slotMetric V a b+3*ε*slotMetric V a (pairAction (U)⁻¹ b)|≤
      (24/(ν^4*(ν^4-3*ε)))*ε^2*slotSize V a*slotSize V b :=
  single_position_expansion hν hg he hs _ a b hb p

example {η : ℝ} (hη : (24/(ν^4*(ν^4-3*ε)))*ε^2≤ η) :
    (∀ k,0< k → k≤ d → PositionTrialBounds ν g ε U (U)⁻¹ k (3*ε) η) ↔
    ∀ k≤ d,∀ a b : SlotArray J (k+1),SlotSymmetric a → SlotSymmetric b →
      |⟪Y U k a,Y U k b⟫_ℝ/V-slotMetric V a b+3*ε*slotMetric V a (pairAction (U)⁻¹ b)|≤
        η*slotSize V a*slotSize V b :=
  higher_expansion_iff_trials hν hg he hs _ hη

end

-- R21 §2 and R7 (58). The rank, labels and physical sites are independent.
section
open Finset
variable {α : Type*} [DecidableEq α] (s : Finset α)
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0< ν) (hg : 0≤ g) (he : 0≤ ε)
    (hs : 3*ε< ν^4)
local notation "I" => Site n M
local notation "Ph" => Phase n M
local notation "v" => hartreeProfile n M hν hg he hs
local notation "ρ" => staticLaw ν g ε v
local notation "J₀" => Set.Icc (0:ℝ) 1

example : Fintype.card (Finpartition s)≤ s.card^s.card := labelled_partition_count s

example (A : Finset α) (m : Finset α → ℝ) (h : m ∅=1)
    (ha : (s ∩ A).Nonempty) (hb : (s\A).Nonempty) :
    partitionCumulant (splitMoments A m) s=0 := split_cumulant_zero A m h ha hb

example : ρ 0=referenceGibbs (hartreeEnergyRoot n M hν hg he hs) :=
  static_law_harmonic hν hg he hs

example : ρ 1=gibbs n M ν g ε := static_law_actual _ _ _ _

example (i : I) (x : Ph) : quarticInsertion v i x=x.1 i^4/4-3*v i*x.1 i^2/2 := rfl

example (hne : s.Nonempty) (F : α → Ph → ℝ) (hf : ∀ i,Function.HasTemperateGrowth (F i))
    (h : ℝ) (hh : h ∈ J₀) :
    let A := originalLabels (I) s
    let K := fun t => jointCumulant (ρ t) (withInsertions v F)
    let d := fun t => -ε*∑ i : I,K t (insert (Sum.inr (Sum.inl i)) A)
    HasDerivWithinAt (fun t => jointCumulant (ρ t) F s) (d h) J₀ h ∧
      HasDerivWithinAt d (ε^2*∑ i : I,∑ j : I,
        K h (insert (Sum.inr (Sum.inr j)) (insert (Sum.inr (Sum.inl i)) A))) J₀ h :=
  (hartree_cumulant_variations hν hg he hs s hne F hf).2.2 h hh

example (i : I) :
    (insert (Sum.inr (Sum.inr i)) (insert (Sum.inr (Sum.inl i))
      (originalLabels (I) s))).card=s.card+2 := by
  simp [originalLabels,Finset.card_insert_of_notMem]

example (F : α → Ph → ℝ) (h : ℝ) (hh : h ∈ J₀)
    (d : α → α → ℝ) (zero : ∀ i,d i i=0) (tri : ∀ i j k,d i k≤ d i j+d j k)
    {x y : α} (hx : x ∈ s) (hy : y ∈ s) (hne : x≠y) (hd : 0≤ d x y)
    {B D a : ℝ} (hB : 0≤ B) (hD : 0≤ D)
    (hm : ∀ t ⊆ s,|labelMoment (ρ h) F t|≤ B^t.card)
    (cov : ∀ u ⊆ s,∀ w ⊆ s,Disjoint u w → u.Nonempty → w.Nonempty →
      ∀ L : ℝ,(∀ i ∈ u,∀ j ∈ w,L≤ d i j) →
      |labelMoment (ρ h) F (u ∪ w)-labelMoment (ρ h) F u*labelMoment (ρ h) F w|≤
        D*Real.exp (-a*L)*B^(u.card+w.card)) :
    |jointCumulant (ρ h) F s|≤(s.card:ℝ)^s.card*s.card.factorial*(s.card:ℝ)*
      (D*Real.exp (-a*(d x y/s.card)))*B^s.card :=
  static_cumulant_cluster hν hg he v
    (fun i => ((physical_hartree_self_consistent hν hg he hs).1 i).1.le)
    hh F d zero tri hx hy hne hd hB hD hm cov

end

-- R7 §2 and R21 §2, step 1. No constants depend on the number of sites.
section
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0< ν) (hg : 0≤ g) (he : 0≤ ε)
variable (c : SlabHeat3D.Field n M) (hc : ∀ i,0≤ c i) {h : ℝ} (hh : h ∈ Icc 0 1)
local notation "I" => Site n M
local notation "Ph" => Phase n M
local notation "ρ" => staticLaw ν g ε c h

example (k : ℕ) : ∃ i : I,∀ j : I,ν^2*(∫ x,x.1 j^(2*(k+1)) ∂ρ)≤
    ((2*k:ℕ)+1:ℝ)*(∫ x,x.1 i^(2*k) ∂ρ) :=
  static_position_recursion hν hg he c hc hh k

example (i : I) (k : ℕ) :
    (∫ x,x.1 i^(2*k) ∂ρ)≤∏ l ∈ Finset.range k,(((2*l:ℕ)+1:ℝ)/ν^2) :=
  static_position_even_moment hν hg he c hc hh k i

example (i : I) (k : ℕ) :
    (∫ x,x.2 i^(2*k) ∂ρ)=∏ l ∈ Finset.range k,((2*l:ℕ)+1:ℝ) :=
  static_momentum_even_moment hν hg he c hc hh k i

example (i : I) (p : ℝ) (hp : 1≤ p) :
    Integrable (fun x => |x.1 i|^p) ρ ∧ Integrable (fun x => |x.2 i|^p) ρ ∧
    (∫ x,|x.1 i|^p ∂ρ)^p⁻¹+(∫ x,|x.2 i|^p ∂ρ)^p⁻¹≤
      4*Real.sqrt ((1+1/ν^2)*5)*Real.sqrt p :=
  static_site_real_moments hν hg he c hc hh i hp

variable {α : Type*} [DecidableEq α] {D : ℝ} (hd : 0≤ D)
variable (loc : α → Site n M) (F : α → Phase n M → ℝ) (hf : ∀ i,SiteTest (loc i) D (F i))
variable (s : Finset α) {r : ℕ} (hr : s.card≤ r)

example (hs : 3*ε< ν^4) (i : α ⊕ (I ⊕ I)) :
    SiteTest (Sum.elim loc (Sum.elim id id) i) (max D (1+6*(1/ν^2)))
      (withInsertions (hartreeProfile n M hν hg he hs) F i) :=
  with_insertions_test hν hg he hs loc F hf i

example : (∫ x,(∏ i ∈ s,F i x)^2 ∂ρ)≤(siteMomentCost ν D r^s.card)^2 :=
  site_product_square hν hg he c hc hh hd loc F hf s hr

example : |labelMoment ρ F s|≤ siteMomentCost ν D r^s.card :=
  site_subset_moment hν hg he c hc hh hd loc F hf s hr

example (l : I) :
    let C := ((s.filter (fun j => loc j=l)).card*siteMomentCost ν D r^s.card)^2
    (∫ x,(positionD l (fun y => ∏ i ∈ s,F i y) x)^2 ∂ρ)≤ C ∧
    (∫ x,(momentumD l (fun y => ∏ i ∈ s,F i y) x)^2 ∂ρ)≤ C :=
  site_coordinate_squares hν hg he c hc hh hd loc F hf s hr l

example (flow : GradientCovarianceBound ν g ρ)
    (d : I → I → ℝ) (dz : ∀ i,d i i=0) (tri : ∀ i j k,d i k≤ d i j+d j k)
    {a C : ℝ} (ha : 0≤ a) (hC : 0≤ C)
    (green : ∀ i,(∑ j,(hartreeMatrix ν g 0 (0 : SlabHeat3D.Field n M))⁻¹ i j*
      Real.exp (a*d i j))≤ C)
    {x y : α} (hx : x ∈ s) (hy : y ∈ s) (hne : x≠y) (hxy : 0≤ d (loc x) (loc y)) :
    |jointCumulant ρ F s|≤
      (rankBase ν D C*(s.card:ℝ)^7)^s.card*Real.exp (-a*(d (loc x) (loc y)/s.card)) :=
  static_rank_cluster hν hg he c hc hh hd loc F hf s flow d dz ha hC green tri hx hy hne hxy

end

-- R4 proof of (28), R7 (58) and R21 §2. The graph and inverse use
-- the open slab. The sole spatial premise below is stated explicitly.
section
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0< ν) (hg : 0≤ g) (he : 0≤ ε)
local notation "I" => Site n M
local notation "Conf" => SlabHeat3D.Field n M

example (i j : I) : IsLeast {k | BondWalk i j k} (slabSteps i j) :=
  shortest_bond_walk i j

example (b : SlabBond n M) : slabSteps (slabBondEnds b).1 (slabBondEnds b).2≤1 :=
  slab_bond_step b

example (i : Site 0 1) : slabSteps i i=0 := slab_steps_self i

example (v : Conf) (hv : ∀ i,0≤ v i) (i : I) :
    (∑ j,greenStep 1 1 ε v i j)≤6/7 := by
  rw [green_step_mass (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)≤1) he hv]
  have a := green_denom_lower he hv (ν:=1) (g:=1) i
  norm_num at a ⊢
  exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) a

example (v : Conf) (hv : ∀ i,0≤ v i) (k : ℕ) :
    (hartreeMatrix ν g ε v)⁻¹=
      (∑ l ∈ Finset.range k,greenStep ν g ε v^l*greenDiagonal ν g ε v)+
      greenStep ν g ε v^k*(hartreeMatrix ν g ε v)⁻¹ :=
  slab_green_expansion hν hg he hv k

example : ∃ a C : ℝ,0< a ∧ 0< C ∧
    ∀ (n M : ℕ) [NeZero M] (ε : ℝ),0≤ ε → ∀ v : SlabHeat3D.Field n M,(∀ i,0≤ v i) →
    ∀ i,(∑ j,(hartreeMatrix ν g ε v)⁻¹ i j*Real.exp (a*slabDistance i j))≤ C :=
  ⟨slabDecayRate ν g,slabGreenBound ν g,slab_decay_pos hν hg,slab_green_bound_pos hν hg,
    fun _ _ _ _ hε _ hv => slab_green_weighted_row hν hg hε hv⟩

example (i : I) {t : ℝ} (ht : 0< t) :
    (∑ j,Real.exp (-t*slabDistance i j))≤(2*(1+1/t))^3 :=
  slab_exponential_sum i ht

variable {α β : Type*} [DecidableEq α] [DecidableEq β] [Fintype β]
variable (hs : 3*ε< ν^4) {h : ℝ} (hh : h ∈ Icc 0 1) {D : ℝ} (hd : 0≤ D)
variable (s : Finset α) (x : α) (e : β ↪ α)
    (labels : s.erase x=Finset.univ.map e) (hx : x ∈ s)
    (p : Site n M) (loc : (β → Site n M) → α → Site n M)
    (fixed : ∀ z,loc z x=p) (free : ∀ z j,loc z (e j)=z j)
    (F : (β → Site n M) → α → Phase n M → ℝ)
    (hf : ∀ z i,SiteTest (loc z i) D (F z i))
local notation "v" => hartreeProfile n M hν hg he hs
local notation "ρ" => staticLaw ν g ε v

example (flow : GradientCovarianceBound ν g (ρ h)) :
    (∑ z,∑ i,|insertedOnce v (ρ h) (F z) s i|)≤
      summedRankCost ν g (max D (1+6*(1/ν^2))) (s.card+1) :=
  pinned_first_sum hν hg he hs hh hd s x e labels hx p loc fixed free F hf flow

example (flow : GradientCovarianceBound ν g (ρ h)) :
    (∑ z,∑ i,∑ j,|insertedTwice v (ρ h) (F z) s i j|)≤
      summedRankCost ν g (max D (1+6*(1/ν^2))) (s.card+2) :=
  pinned_second_sum hν hg he hs hh hd s x e labels hx p loc fixed free F hf flow

example (flow : GradientCovarianceBound ν g (ρ h)) {y : α} (hy : y ∈ s) (hne : x≠y) :
    let f := fun z t => jointCumulant (ρ t) (F z) s
    let cost := fun L (r : ℕ) => (summedRankBase ν g L*(r:ℝ)^13)^r
    let E := max D (1+6*(1/ν^2))
    (∑ z,|f z h|)≤ cost D s.card ∧
    (∑ z,|derivWithin (f z) (Icc 0 1) h|)≤ ε*cost E (s.card+1) ∧
    (∑ z,|iteratedDerivWithin 2 (f z) (Icc 0 1) h|)≤ ε^2*cost E (s.card+2) :=
  pinned_variation_bounds hν hg he hs hh hd s x e labels hx p loc fixed free F hf flow hy hne

-- Substitute the two intermediate finite-time identities of
-- R7 into the growing-rank bound of R21, including both endpoints.
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (noise : ∀ L : ℝ≥0,Ω → ThermalRecord n M L)
    (stationary : ∀ (L : ℝ≥0) (t : ℝ),t ∈ Icc (0:ℝ) L →
      MeasurePreserving (fun z : Phase n M × Ω =>
        gradientEndpoint ν g ε (hartreeProfile n M hν hg he hs) h (noise L z.2) t z.1)
        ((staticLaw ν g ε (hartreeProfile n M hν hg he hs) h).prod P)
        (staticLaw ν g ε (hartreeProfile n M hν hg he hs) h))
    (identity : ∀ (L : ℝ≥0) (f l : Phase n M → ℝ),
      Function.HasTemperateGrowth f → Function.HasTemperateGrowth l →
      (∫ a,f a*l a ∂(staticLaw ν g ε (hartreeProfile n M hν hg he hs) h))-
        (∫ z,f (gradientEndpoint ν g ε (hartreeProfile n M hν hg he hs) h
          (noise L z.2) L z.1)*l z.1 ∂((staticLaw ν g ε (hartreeProfile n M hν hg he hs) h).prod P))=
        ∫ t in Ioc (0:ℝ) L,∫ z,gradientPair ν g ε (hartreeProfile n M hν hg he hs) h
          f l t z.1 (noise L z.2) ∂((staticLaw ν g ε (hartreeProfile n M hν hg he hs) h).prod P))
include stationary identity in
example {y : α} (hy : y ∈ s) (hne : x≠y) :
    let f := fun z t => jointCumulant (ρ t) (F z) s
    let cost := fun L (r : ℕ) => (summedRankBase ν g L*(r:ℝ)^13)^r
    let E := max D (1+6*(1/ν^2))
    (∑ z,|f z h|)≤ cost D s.card ∧
    (∑ z,|derivWithin (f z) (Icc 0 1) h|)≤ ε*cost E (s.card+1) ∧
    (∑ z,|iteratedDerivWithin 2 (f z) (Icc 0 1) h|)≤ ε^2*cost E (s.card+2) :=
  pinned_variation_bounds hν hg he hs hh hd s x e labels hx p loc fixed free F hf
    (gradient_covariance_of_finite_identity hν hg he v
      (fun i => ((physical_hartree_self_consistent hν hg he hs).1 i).1.le)
      hh P noise stationary identity) hy hne

-- Intermediate reduction to the Gaussian weak limit.
example (heat : GradientHeatLimit ν g ε v h) {y : α} (hy : y ∈ s) (hne : x≠y) :
    let f := fun z t => jointCumulant (ρ t) (F z) s
    let cost := fun L (r : ℕ) => (summedRankBase ν g L*(r:ℝ)^13)^r
    let E := max D (1+6*(1/ν^2))
    (∑ z,|f z h|)≤ cost D s.card ∧
    (∑ z,|derivWithin (f z) (Icc 0 1) h|)≤ ε*cost E (s.card+1) ∧
    (∑ z,|iteratedDerivWithin 2 (f z) (Icc 0 1) h|)≤ ε^2*cost E (s.card+2) :=
  pinned_variation_bounds hν hg he hs hh hd s x e labels hx p loc fixed free F hf
    (gradient_covariance_of_heat hν hg he v
      (fun i => ((physical_hartree_self_consistent hν hg he hs).1 i).1.le)
      hh heat) hy hne

-- R21 §2 after proving the auxiliary covariance estimate.
example {y : α} (hy : y ∈ s) (hne : x≠y) :
    let f := fun z t => jointCumulant (ρ t) (F z) s
    let cost := fun L (r : ℕ) => (summedRankBase ν g L*(r:ℝ)^13)^r
    let E := max D (1+6*(1/ν^2))
    (∑ z,|f z h|)≤ cost D s.card ∧
    (∑ z,|derivWithin (f z) (Icc 0 1) h|)≤ ε*cost E (s.card+1) ∧
    (∑ z,|iteratedDerivWithin 2 (f z) (Icc 0 1) h|)≤ ε^2*cost E (s.card+2) :=
  static_pinned_variations hν hg he hs hh hd s x e labels hx p loc fixed free F hf hy hne

end

-- R7 §2 uses a separate full-phase additive drive for the static proof.
section
open scoped ContDiff Topology
open Filter
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0< ν) (hg : 0≤ g) (he : 0≤ ε)
local notation "I" => Site n M
local notation "Ph" => Phase n M
local notation "K" => hartreeMatrix ν g 0 (0 : SlabHeat3D.Field n M)
variable (c : SlabHeat3D.Field n M) (hc : ∀ i,0≤ c i) {h : ℝ} (hh : h ∈ Icc 0 1)
variable {L : ℝ≥0} (w : ThermalRecord n M L) (x : Phase n M) {s : ℝ} (ht : s ∈ Icc (0:ℝ) L)

example (i j : I) :
    IntegrableOn (fun t => bareHeat ν g j t i) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ),bareHeat ν g j t i)=K⁻¹ i j :=
  ⟨bare_heat_integrable hν hg i j,bare_heat_integral hν hg i j⟩

example (u : Ph) :
    fderiv ℝ (gradientDrift ν g ε c h) x u =
      ((fun i => -(K *ᵥ u.1) i-
        (3*(1-h)*ε*c i+3*h*ε*x.1 i^2)*u.1 i),-u.2) :=
  gradient_drift_linearization c x u

example : IsRecord (gradientDrift ν g ε c h) (extendRecord w) x L
    (extendRecord (gradientPath ν g ε c h w x)) ∧
    ContDiff ℝ ∞ (gradientPath ν g ε c h w) :=
  ⟨gradient_path_record hg he c hc hh w x,smooth_gradient_path hg he c hc hh w⟩

example (i j : I) :
    let J := fderiv ℝ (gradientPath ν g ε c h w) x
    let q := extendRecord (J (Pi.single j 1,0)) s
    let p := extendRecord (J (0,Pi.single j 1)) s
    (0≤ q.1 i ∧ q.1 i≤ bareHeat ν g j s i) ∧ q.2 i=0 ∧ p.1 i=0 ∧
      p.2 i=Real.exp (-s)*(if i=j then 1 else 0) :=
  gradient_jacobian_comparison hν hg he c hc hh w x ht i j

example (y : Ph) :
    ‖gradientEndpoint ν g ε c h w s x-gradientEndpoint ν g ε c h w s y‖≤
      (Real.exp (-(ν^2*s))+Real.exp (-s))*‖x-y‖ :=
  gradient_endpoint_contraction hν hg he c hc hh w x y ht

example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (noise : ∀ T : ℝ≥0,Ω → ThermalRecord n M T)
    (stationary : ∀ (T : ℝ≥0) (t : ℝ),t ∈ Icc (0:ℝ) T →
      MeasurePreserving (fun z : Ph × Ω => gradientEndpoint ν g ε c h (noise T z.2) t z.1)
        ((staticLaw ν g ε c h).prod P) (staticLaw ν g ε c h))
    {f l : Ph → ℝ} (hf : Function.HasTemperateGrowth f) (hl : Function.HasTemperateGrowth l) :
    Tendsto (fun N : ℕ => ∫ z,f (gradientEndpoint ν g ε c h (noise N z.2) N z.1)*l z.1
      ∂((staticLaw ν g ε c h).prod P)) atTop
        (𝓝 ((∫ x,f x ∂(staticLaw ν g ε c h))*(∫ x,l x ∂(staticLaw ν g ε c h)))) :=
  gradient_correlation_limit hν hg he c hc hh P noise stationary hf hl
end

-- R7 (58). Intermediate implications from the short Gaussian
-- translation limit. Keep the two independent noise records explicit.
section
open Filter
open scoped Topology
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0< ν) (hg : 0≤ g) (he : 0≤ ε)
variable (c : SlabHeat3D.Field n M) (hc : ∀ i,0≤ c i) {h : ℝ} (hh : h ∈ Icc 0 1)
local notation "Ph" => Phase n M
local notation "Ω" => GradientNoise n M
local notation "P" => gradientNoiseLaw n M
local notation "ρ" => staticLaw ν g ε c h
local notation "Y" => gradientState ν g ε c h
variable {f l : Phase n M → ℝ} (hf : Function.HasTemperateGrowth f)
    (hl : Function.HasTemperateGrowth l) (t : ℝ≥0)

example : ∀ᵐ w ∂P,∀ (x : Ph) (u : ℝ≥0),
    Y (t+u) x w=Y u (Y t x w) (gradientFuture t w) :=
  gradient_state_restart hg he c hc hh t

example : ∃ B,MomentBound ((ρ).prod P) B ∧ ∀ (z : Ph × Ω) s,s ∈ Icc (0:ℝ) t →
    ‖gradientEndpoint ν g ε c h (gradientNoiseRecord t z.2) s z.1‖≤ B z :=
  gradient_prepared_moments hν hg he c hc hh t

example (u : ℝ≥0) :
    (∫ z,f (Y t (Y u z.1.1 z.1.2) z.2)*l z.1.1 ∂(((ρ).prod P).prod P))=
      ∫ z,f (Y (u+t) z.1 z.2)*l z.1 ∂((ρ).prod P) :=
  gradient_transition_eq hν hg he c hc hh hf hl t u

example : Tendsto (fun s : ℝ =>
    (gradientTransition ν g ε c h f l t s.toNNReal-translatedCorrelation ν g ε c h f l t s)/s)
    (𝓝[>] 0) (𝓝 (∫ z,fderiv ℝ (fun y => f (Y t y z.2)) z.1.1
      (gradientDrift ν g ε c h z.1.1)*l z.1.1 ∂(((ρ).prod P).prod P))) :=
  diffusion_drift_average hν hg he c hc hh hf hl t

example {s : ℝ} (hs : 0≤ s) :
    translatedCorrelation ν g ε c h f l t s=
      ∫ z,f (Y t (z.1.1+Real.sqrt (2*s) • gradientVectorPhase z.1.2) z.2)*l z.1.1
        ∂(((ρ).prod (gradientNormals n M)).prod P) :=
  translated_eq_gaussian hν hg he c hc hh hf hl t hs

example (heat : GradientHeatLimit ν g ε c h) :
    (∫ x,f x*l x ∂ρ)-(∫ z,f (Y t z.1 z.2)*l z.1 ∂((ρ).prod P))=
      ∫ s in Ioc (0:ℝ) t,∫ z,gradientPair ν g ε c h f l s z.1
        (gradientNoiseRecord t z.2) ∂((ρ).prod P) :=
  diffusion_finite_identity hν hg he c hc hh
    (gradient_short_of_heat hν hg he c hc hh heat) t hf hl

example (heat : GradientHeatLimit ν g ε c h) :
    MeasurePreserving (fun z : Ph × Ω => Y t z.1 z.2) ((ρ).prod P) ρ :=
  diffusion_stationary hν hg he c hc hh
    (gradient_short_of_heat hν hg he c hc hh heat) t t ⟨t.coe_nonneg,le_rfl⟩
end

-- R7 §2 on the actual auxiliary law, with no stationarity, generator
-- or covariance assumption.
section
open Filter
open scoped Topology
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0< ν) (hg : 0≤ g) (he : 0≤ ε)
variable (c : SlabHeat3D.Field n M) (hc : ∀ i,0≤ c i) {h : ℝ} (hh : h ∈ Icc 0 1)
local notation "Ph" => Phase n M
local notation "P" => gradientNoiseLaw n M
local notation "ρ" => staticLaw ν g ε c h
local notation "Y" => gradientState ν g ε c h
local notation "T" => staticSemigroup ν g ε c h
variable {f l : Phase n M → ℝ} (hf : Function.HasTemperateGrowth f)
    (hl : Function.HasTemperateGrowth l) (t : ℝ≥0)

example (ht : 0< t) :
    Tendsto (fun s : ℝ =>
      (gaussianCorrelation ν g ε c h f l t s-gaussianCorrelation ν g ε c h f l t 0)/s)
      (𝓝[>] 0) (𝓝 (-diffusionRate ν g ε c h t f l t-diffusionDriftTerm ν g ε c h f l t)) :=
  gradient_heat_limit hν hg he c hc hh f l hf hl t ht

example : MeasurePreserving (fun z : Ph × GradientNoise n M => Y t z.1 z.2) ((ρ).prod P) ρ :=
  static_diffusion_stationary hν hg he c hc hh t

example (x : Ph) :
    HasFDerivAt (T t f) (∫ w,fderiv ℝ (fun y => f (Y t y w)) x ∂P) x :=
  (static_semigroup_derivative hν hg he c hc hh hf t x).2

example :
    let D := fun s : ℝ => ∫ x,∑ i,
      (positionD i (T s.toNNReal f) x*positionD i l x+
       momentumD i (T s.toNNReal f) x*momentumD i l x) ∂ρ
    IntegrableOn D (Ioi 0) ∧
    (∫ x,f x*l x ∂ρ)-(∫ x,f x ∂ρ)*(∫ x,l x ∂ρ)=∫ s in Ioi (0:ℝ),D s :=
  static_semigroup_covariance hν hg he c hc hh hf hl

example : GradientCovarianceBound ν g ρ := static_gradient_covariance hν hg he c hc hh

example {α : Type*} [DecidableEq α] {D : ℝ} (hd : 0≤ D) (s : Finset α)
    (loc : α → Site n M) (F : α → Ph → ℝ) (u : ∀ i,SiteTest (loc i) D (F i))
    {x y : α} (hx : x ∈ s) (hy : y ∈ s) (hne : x≠y) :
    |jointCumulant ρ F s|≤ rankPrefactor ν g D s.card*
      Real.exp (-slabDecayRate ν g*(slabDistance (loc x) (loc y)/s.card)) :=
  static_rank_decay hν hg he hh hd s c hc loc F u hx hy hne
end

-- R21 §2. Both sides of one mixed block can have arbitrary positive size.
-- Check the original q,p entries and all powers of epsilon explicitly.
section
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0< ν) (hg : 0≤ g) (he : 0≤ ε)
variable (hs : 3*ε< ν^4) {h : ℝ} (hh : h ∈ Icc 0 1)
variable {α β : Type*} [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β]
local notation "J" => SlabCoord (Site n M)
local notation "v" => hartreeProfile n M hν hg he hs

example :
    let r := Fintype.card α+Fintype.card β
    (∀ a : α → J,rawBlockSums ν g ε h r
      (fun d : β → J => mixedCumulant ν g ε v a d)) ∧
    (∀ d : β → J,rawBlockSums ν g ε h r
      (fun a : α → J => mixedCumulant ν g ε v a d)) :=
  mixed_cumulant_rows_columns hν hg he hs hh

example (a : α → J) :
    let f := fun (d : β → J) t => jointCumulant (staticLaw ν g ε v t)
      (fun i x => energyChart 1 x (Sum.elim a d i)) Finset.univ
    let r := Fintype.card α+Fintype.card β
    let cost := fun D (k : ℕ) => (2*summedRankBase ν g D*(k:ℝ)^13)^k
    let E := max 4 (1+6*(1/ν^2))
    (∑ d,|f d h|)≤ cost 4 r ∧
    (∑ d,|derivWithin (f d) (Icc 0 1) h|)≤ ε*cost E (r+1) ∧
    (∑ d,|iteratedDerivWithin 2 (f d) (Icc 0 1) h|)≤ ε^2*cost E (r+2) :=
  (mixed_cumulant_rows_columns (β:=β) hν hg he hs hh).1 a
end

-- R15 §3 and R21 §2 step 3. Check the normalized coefficients on the
-- actual interpolation, the exact partition restriction, and the
-- undifferentiated operator between two arbitrary unscaled orders.
section
variable {n M : ℕ} [NeZero M] {ν g ε h : ℝ}
    (hν : 0< ν) (hg : 0≤ g) (he : 0≤ ε) (hs : 3*ε< ν^4) (hh : h ∈ Icc (0:ℝ) 1)
    {α β : Type*} [DecidableEq α] [DecidableEq β]
local notation "J" => SlabCoord (Site n M)
local notation "μ" => staticLaw ν g ε (hartreeProfile n M hν hg he hs) h

example (ρ : Measure (Phase n M)) [IsProbabilityMeasure ρ] (F : α → Phase n M → ℝ)
    (x : Phase n M) (s : Finset α) :
    (∑ b ∈ s.powerset,appellCoefficient ρ F b x*(∫ y,∏ i ∈ s\b,F i y ∂ρ))=
      ∏ i ∈ s,F i x :=
  congrFun (appell_normalization ρ F x) s

example (F : α → Phase n M → ℝ) (hf : ∀ i,Function.HasTemperateGrowth (F i))
    (s : Finset α) (hpos : s.Nonempty) : (∫ x,appellCoefficient μ F s x ∂μ)=0 :=
  (static_appell_centered hν hg he hh _
    (fun i => ((physical_hartree_self_consistent hν hg he hs).1 i).1.le) F hf hpos).2

example (F : α → Phase n M → ℝ) (hf : ∀ i,Function.HasTemperateGrowth (F i))
    (A s : Finset α) :
    (∫ x,appellCoefficient μ F (s ∩ A) x*appellCoefficient μ F (s\A) x ∂μ)=
      ∑ p ∈ crossingPartitions A s,∏ b ∈ p.parts,jointCumulant μ F b :=
  (static_appell_gram hν hg he hh _
    (fun i => ((physical_hartree_self_consistent hν hg he hs).1 i).1.le) F hf A s).2

example (A s : Finset α) (p : Finpartition s) :
    p ∈ crossingPartitions A s ↔ ∀ b ∈ p.parts,(b ∩ A).Nonempty ∧ (b\A).Nonempty :=
  mem_crossing

variable [Fintype α] [Fintype β]

example :
    let r := Fintype.card α+Fintype.card β
    let R := (r:ℝ)^r*(2*summedRankBase ν g 4*(r:ℝ)^13)^r
    let G := fun (a : α → J) (d : β → J) => ∫ x,rawAppell μ a x*rawAppell μ d x ∂μ
    (∀ a,(∑ d,|G a d|)≤ R) ∧ (∀ d,(∑ a,|G a d|)≤ R) :=
  raw_appell_rows_columns hν hg he hs hh

example {L : ℕ} (ha : Fintype.card α≤ L) (hd : Fintype.card β≤ L) (X : (β → J) → ℝ) :
    (∑ a : α → J,(∑ d,(∫ x,rawAppell μ a x*rawAppell μ d x ∂μ)*X d)^2)≤
      Real.exp ((2*(2*summedRankBase ν g 4+28))*((L:ℝ)+1)^2)^2*∑ d,X d^2 :=
  raw_gram_operator hν hg he hs hh ha hd X
end

-- R21 §2 step 3, before changing basis. Check both orders of the
-- marks, the absolute sums at a common point, the original endpoint
-- laws, the sign of the insertion, and the coupling powers.
section
variable {n M : ℕ} [NeZero M] {ν g ε h : ℝ}
    (hν : 0< ν) (hg : 0≤ g) (he : 0≤ ε) (hs : 3*ε< ν^4) (hh : h ∈ Icc (0:ℝ) 1)
    {α β : Type*} [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β]
local notation "J" => SlabCoord (Site n M)
local notation "v" => hartreeProfile n M hν hg he hs
local notation "ρ" => referenceGibbs (hartreeEnergyRoot n M hν hg he hs)
local notation "W" => Icc (0:ℝ) 1
local notation "G" => fun (a : α → J) (d : β → J) (t : ℝ) =>
  rawAppellGram (staticLaw ν g ε v t) a d

example (a : α → J) (d : β → J) :
    let f := fun b => rawCumulant ν g ε v b (Sum.elim a d)
    iteratedDerivWithin 2 (G a d) W h=
      ∑ p ∈ crossingPartitions (leftLabels α β) Finset.univ,
        ∑ i ∈ p.parts,∑ j ∈ p.parts,∏ b ∈ p.parts,
          iteratedDerivWithin ((if b=i then 1 else 0)+(if b=j then 1 else 0)) (f b) W h := by
  simpa only [secondProduct,variedProduct,addInsertion,Pi.zero_apply,zero_add] using
    (twice_along_values (raw_gram_differentiation hν hg he hs a d)).2 hh

example (a : α → J) :
    let C := variationCost ν g (Fintype.card α+Fintype.card β)
    (∑ d,|derivWithin (G a d) W h|)≤ ε*C ∧
      (∑ d,|iteratedDerivWithin 2 (G a d) W h|)≤ ε^2*C :=
  ((raw_gram_variations (β:=β) hν hg he hs).1 a).2 h hh

example (d : β → J) :
    (∑ a,|iteratedDerivWithin 2 (G a d) W h|)≤
      ε^2*variationCost ν g (Fintype.card α+Fintype.card β) :=
  (((raw_gram_variations (α:=α) hν hg he hs).2 d).2 h hh).2

example (a : α → J) (d : β → J) :
    let f := fun i x => energyChart 1 x (Sum.elim a d i)
    derivWithin (G a d) W 0=ε*(∑ p ∈ crossingPartitions (leftLabels α β) Finset.univ,
      ∑ b ∈ p.parts,(∏ q ∈ p.parts.erase b,jointCumulant ρ f q)*(-∑ i,insertedOnce v ρ f b i)) :=
  raw_first_at_harmonic hν hg he hs a d

variable {L : ℕ} (ha : Fintype.card α≤ L) (hd : Fintype.card β≤ L)
local notation "R" => Real.exp (variationExponent ν g*((L:ℝ)+1)^2)
local notation "Δ" => fun (a : α → J) (d : β → J) =>
  rawAppellGram (gibbs n M ν g ε) a d-rawAppellGram ρ a d
include ha hd

example (X : (β → J) → ℝ) :
    (∑ a : α → J,(∑ d,iteratedDerivWithin 2 (G a d) W h*X d)^2)≤(ε^2*R)^2*∑ d,X d^2 :=
  (raw_gram_derivative_operators hν hg he hs hh ha hd).2 X

example (X : (β → J) → ℝ) :
    (∑ a : α → J,(∑ d,Δ a d*X d)^2)≤(ε*R)^2*∑ d,X d^2 :=
  (raw_gram_taylor hν hg he hs ha hd).1 X

example (X : (β → J) → ℝ) :
    (∑ a : α → J,(∑ d,(Δ a d-ε*harmonicFirstEntry v ρ a d)*X d)^2)≤
      (ε^2*R)^2*∑ d,X d^2 :=
  raw_harmonic_expansion hν hg he hs ha hd X

example (hp : 0< ε) (X : (β → J) → ℝ) :
    (∑ a : α → J,(∑ d,((Δ a d-derivWithin (G a d) W 0)/ε^2)*X d)^2)≤ R^2*∑ d,X d^2 :=
  (raw_gram_scaled_taylor hν hg he hs ha hd hp).2 X

example (hp : 0< ε) (X : (β → J) → ℝ) :
    (∑ a : α → J,(∑ d,harmonicFirstEntry v ρ a d*X d)^2)≤ R^2*∑ d,X d^2 :=
  raw_harmonic_first_bound hν hg he hs hp ha hd X
end

-- R21 §2 step 3. Independent checks retain both factorial weights,
-- the actual laws, the direct sum from degree zero, and the single
-- constant shared by the Gram, first coefficient and scaled remainder.
section
variable {n M : ℕ} [NeZero M] {ν g ε h : ℝ}
    (hν : 0< ν) (hg : 0≤ g) (he : 0≤ ε) (hs : 3*ε< ν^4) (hh : h ∈ Icc (0:ℝ) 1)
    {k l L : ℕ}
local notation "J" => SlabCoord (Site n M)
local notation "v" => hartreeProfile n M hν hg he hs
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "ρ" => referenceGibbs U
local notation "γ" => gibbs n M ν g ε
local notation "μ" => staticLaw ν g ε v
local notation "T" => DegreeIndex J L
local notation "R" => Real.exp (chartExponent ν g (variationExponent ν g)*((L:ℝ)+1)^2)

example (a : Fin k → J) (x : Phase n M) :
    appellCoefficient (μ h) (fun i y => energyChart U y (a i)) Finset.univ x=
      ∑ b : Fin k → J,(∏ i,chartEntry U (a i) (b i))*rawAppell (μ h) b x :=
  energy_appell_change hν hg he hs hh U a x

example (a : Fin k → J) (d : Fin l → J) :
    (∫ x,energyAppell U (μ h) a x*energyAppell U (μ h) d x ∂μ h)=
      ∑ b,∑ e,(∏ i,chartEntry U (a i) (b i))*(∏ j,chartEntry U (d j) (e j))*
        rawAppellGram (μ h) b e :=
  (energy_gram_change hν hg he hs hh U a d).2

example (a d : T) :
    degreeGram U γ a d=(∫ x,energyAppell U γ a.2 x*energyAppell U γ d.2 x ∂γ)/
      (Real.sqrt (a.1.val.factorial:ℝ)*Real.sqrt (d.1.val.factorial:ℝ)) := rfl

example (K P : ∀ i : Fin (L+1),SlotArray J i.val) :
    (∑ a,degreeCoordinates K a*degreeCoordinates P a)/slabVolume n M=
      ∑ i,slotMetric (slabVolume n M) (K i) (P i) :=
  degree_coordinates_metric _ K P

example (y z : T → ℝ) :
    (∫ x,degreeEvaluation U (μ h) y x*degreeEvaluation U (μ h) z x ∂μ h)=
      ∑ a,∑ d,y a*z d*degreeGram U (μ h) a d :=
  (degree_gram_integral hν hg he hs hh y z).2

example (a d : T) :
    derivWithin (fun t => degreeGram U (μ t) a d) (Icc 0 1) 0=ε*degreeFirst U v ρ a d :=
  degree_gram_first_at_zero hν hg he hs a d

example (z : T → ℝ) :
    (∑ a : T,(∑ d,(degreeGram U γ a d-degreeGram U ρ a d)*z d)^2)≤
      (ε*R)^2*∑ d,z d^2 :=
  degree_gram_difference hν hg he hs z

example (z : T → ℝ) :
    (∑ a : T,(∑ d,(degreeGram U γ a d-degreeGram U ρ a d-ε*degreeFirst U v ρ a d)*z d)^2)≤
      (ε^2*R)^2*∑ d,z d^2 :=
  degree_gram_taylor hν hg he hs z

example (z : T → ℝ) :
    (∑ a : T,(∑ d,iteratedDerivWithin 2 (fun t => degreeGram U (μ t) a d) (Icc 0 1) h*z d)^2)≤
      (ε^2*R)^2*∑ d,z d^2 :=
  (degree_gram_derivative_bounds hν hg he hs hh).2 z

example (hp : 0< ε) (z : T → ℂ) :
    let D := Real.exp (degreeExponent ν g*((L:ℝ)+1)^2)
    let cap := D^2*∑ d,‖z d‖^2
    (∑ a : T,‖∑ d,(degreeGram U (μ h) a d:ℂ)*z d‖^2)≤ cap ∧
    (∑ a : T,‖∑ d,(degreeFirst U v ρ a d:ℂ)*z d‖^2)≤ cap ∧
    (∑ a : T,‖∑ d,(((degreeGram U γ a d-degreeGram U ρ a d-ε*degreeFirst U v ρ a d)/ε^2:ℝ):ℂ)*z d‖^2)≤ cap := by
  obtain ⟨a,b,c⟩ := degree_gram_budget (n:=n) (M:=M) (L:=L) hν hg he hs hh hp
  exact ⟨array_bound_complex a z,array_bound_complex b z,array_bound_complex c z⟩
end

-- R21 §2 step 4 and the coefficient estimate in R20 (173).
section
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ}
    (hν : 0< ν) (hg : 0≤ g) (he : 0≤ ε) (hs : 3*ε< ν^4)
    {k L b : ℕ} {C : ℝ}
local notation "J" => SlabCoord (Site n M)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "ρ" => referenceGibbs U
local notation "γ" => gibbs n M ν g ε
local notation "T" => DegreeIndex J L
local notation "G" => actualDegreeGram (n:=n) (M:=M) (L:=L) hν hg he hs

example (a : Fin k → J) (K : SlotArray J k) (hk : SlotSymmetric K) :
    (∑ d,energyAppellGram U ρ a d*K d)=(k.factorial:ℝ)*K a :=
  harmonic_factorial_row hν hg he hs a K hk

example (y : T → ℂ) (hy : y ∈ symmetricDegrees J L) (a : T) :
    (∑ d,(degreeGram U ρ a d:ℂ)*y d)=y a :=
  harmonic_degree_identity hν hg he hs y hy a

example (hb : L≤ b) (hc : max 0 (degreeExponent ν g)≤ C)
    (small : ε*Real.exp (C*((b:ℝ)+1)^4)≤1/10) :
    ∃ B : symmetricDegrees J L →ₗ[ℂ] symmetricDegrees J L,
      (∀ x,G (B x)=x) ∧ (∀ y,B (G y)=y) ∧
      ∀ x,(∑ a,‖(B x).val a‖^2)≤4*∑ a,‖x.val a‖^2 :=
  principal_gram_inverse hν hg he hs hb hc small

example (hb : L+1≤ b) (hc : max 0 (degreeExponent ν g)≤ C)
    (small : ε*Real.exp (C*((b:ℝ)+1)^4)≤1/10)
    (y : (Fin (L+1) → J) → ℂ) (hy : ∀ p t,y (slotPerm p t)=y t) :
    ∃ z : symmetricDegrees J L,
      (∀ a : T,(∫ x,(normalizedAppell U γ a x:ℂ)*
        (appellCombination U γ (topColumns J (L+1)) y x-
          appellCombination U γ (principalRows J (Nat.le_succ L)) z.val x) ∂γ)=0) ∧
      (∀ w,lowAppellOrthogonal hν hg he hs (Nat.lt_succ_self L) y w → w=z) ∧
      (∑ a,‖z.val a‖^2)≤
        (2*ε*Real.exp (chartExponent ν g (variationExponent ν g)*(((L+1:ℕ):ℝ)+1)^2))^2*
          ∑ d,‖y d‖^2 :=
  low_appell_projection hν hg he hs (Nat.lt_succ_self L) hb hc small y hy
end

-- R20 (173) in the full R21 §2 degree range.
section
open scoped ComplexConjugate
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ}
    (hν : 0< ν) (hg : 0≤ g) (he : 0≤ ε) (hs : 3*ε< ν^4)
    {L b : ℕ} {C : ℝ}
local notation "J" => SlabCoord (Site n M)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "γ" => gibbs n M ν g ε
local notation "Ph" => Phase n M
local notation "X" => Fin (L+1) → J
local notation "R" => Real.exp (C*((b:ℝ)+1)^4)

example : Submodule.span ℂ (Set.range (fun a : DegreeIndex J L => fun x =>
    (normalizedAppell U γ a x:ℂ)))=phasePolys n M L := by
  letI := gibbs_probability (n:=n) (M:=M) hν hg he
  exact appell_span_phase_polys U γ U⁻¹ (physical_energy_root_inverse hν hg he hs).1

example (H K : (Fin 0 → J) → ℂ) :
    energyAppellTensor U γ K=energyTop U K ∧
    (∫ x,conj (energyTop U H x)*energyTop U K x ∂γ)=∑ a,conj (H a)*K a := by
  letI := gibbs_probability (n:=n) (M:=M) hν hg he
  exact ⟨(constant_appell_grade U γ K).1,constant_grade_pair U γ H K⟩

example (hb : L+1≤ b) (hc : 2*gradeExponent ν g≤ C)
    (small : ε*Real.exp (C*((b:ℝ)+1)^4)≤1/10) (K : X → ℂ) (hk : ∀ p t,K (slotPerm p t)=K t) :
    ∃! f : Ph → ℂ,(f-(fun x => ∑ a,((∏ i,energyChart U x (a i):ℝ):ℂ)*K a)) ∈
      phasePolys n M L ∧ ∀ p ∈ phasePolys n M L,
        Integrable (fun x => conj (p x)*f x) γ ∧ (∫ x,conj (p x)*f x ∂γ)=0 :=
  (orthogonal_degree_norm hν hg he hs hb hc small K hk).1

example (hb : L+1≤ b) (hc : 2*gradeExponent ν g≤ C)
    (small : ε*Real.exp (C*((b:ℝ)+1)^4)≤1/10) (K : X → ℂ) (hk : ∀ p t,K (slotPerm p t)=K t) {f : Ph → ℂ}
    (hf : IsGibbsGrade U γ K f) :
    Real.sqrt ((∫ x,‖(∑ a,(energyAppell U γ a x:ℂ)*K a)-f x‖^2 ∂γ)/slabVolume n M)≤
      ε*R*Real.sqrt ((∑ a,‖K a‖^2)/slabVolume n M) :=
  ((orthogonal_degree_norm hν hg he hs hb hc small K hk).2 f hf).2

example (hb : L+1≤ b) (hc : 2*gradeExponent ν g≤ C)
    (small : ε*Real.exp (C*((b:ℝ)+1)^4)≤1/10) :
    ∃ A : (X → ℂ) →ₗ[ℂ] (X → ℂ),
      (∀ K p t,A K (slotPerm p t)=A K t) ∧
      (∀ H K f g',IsGibbsGrade U γ H f → IsGibbsGrade U γ K g' →
        Integrable (fun x => conj (f x)*g' x) γ ∧
        (∫ x,conj (f x)*g' x ∂γ)=((L+1).factorial:ℂ)*∑ a,conj (H a)*A K a) ∧
      ∀ K,(∀ p t,K (slotPerm p t)=K t) →
        (∑ a,‖A K a-K a‖^2)≤(ε*R)^2*∑ a,‖K a‖^2 ∧
        (∑ a,‖A K a-K a-(ε:ℂ)*topFirstAction hν hg he hs K a‖^2)≤
          (ε^2*R)^2*∑ a,‖K a‖^2 :=
  orthogonal_degree_gram hν hg he hs hb hc small
end

-- R20 (174) and the single connected insertion, with the original
-- normalization and all unordered pairs of distinct occurrence labels.
section
open scoped ComplexConjugate
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ}
    (hν : 0< ν) (hg : 0≤ g) (he : 0≤ ε) (hs : 3*ε< ν^4)
    {k L b : ℕ} {C : ℝ}
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "v" => hartreeProfile n M hν hg he hs
local notation "ρ" => referenceGibbs U
local notation "γ" => gibbs n M ν g ε
local notation "X" => Fin (L+1) → J

example (i : I) (x : Phase n M) :
    (∑ j,chartEntry U⁻¹ (.inl i) j*energyChart U x j)=x.1 i :=
  site_vector_position hν hg he hs i x

example {α : Type*} [DecidableEq α] [Fintype α] (a : α → J) (s : Finset α)
    (hne : s.Nonempty) (i : I) :
    insertedOnce v ρ (fun j x => energyChart U x (a j)) s i=
      if s.card=4 then 6*∏ j ∈ s,chartEntry U⁻¹ (.inl i) (a j) else 0 :=
  energy_quartic_cumulant hν hg he hs a hne i

example (s : LegPair k) :
    (k.choose 2:ℝ)*((k-2).factorial:ℝ)/(k.factorial:ℝ)=1/2 := by
  have h := chosen_pair_factor s
  have e : Fintype.card (LegPair k)=k.choose 2 := by simp [LegPair]
  rw [e] at h
  have p : (k.factorial:ℝ)≠0 := by positivity
  rw [div_eq_iff p] at h ⊢
  linarith

example (s : LegPair k) (a : Fin k → J) (b : Fin 2 → J) (j : Fin k) (hj : j ∉ s.val) :
    fillLegs s b (a ∘ restLegs s) j=a j := untouched_leg s b a hj

example (s : LegPair k) (K : (Fin k → J) → ℂ) (a : Fin k → J) :
    let p := s.val.orderEmbOfFin (leg_pair_card s)
    let r := fun (i : I) (j : J) => chartEntry U⁻¹ (.inl i) j
    twoLegAction U⁻¹ s K a=
      ∑ b : Fin 2 → J,((∑ i,(r i (a (p 0))*r i (a (p 1)))*(r i (b 0)*r i (b 1)):ℝ):ℂ)*
        K (fillLegs s b (a ∘ restLegs s)) := rfl

example (s : LegPair k) (K : (Fin k → J) → ℂ) :
    (∑ a,‖twoLegAction U⁻¹ s K a‖^2)≤((1+1/ν)^4)^2*∑ a,‖K a‖^2 :=
  two_leg_bound hν hg he hs s K

example (hp : 0< ε) (K : X → ℂ) (hk : ∀ p t,K (slotPerm p t)=K t) (a : X) :
    topFirstAction hν hg he hs K a=
      -(3:ℂ)*∑ s : LegPair (L+1),twoLegAction U⁻¹ s K a :=
  top_first_identified hν hg he hs hp K hk a

example (hb : L+1≤ b) (hc : 2*gradeExponent ν g≤ C)
    (small : ε*Real.exp (C*((b:ℝ)+1)^4)≤1/10) :
    ∃ G : (X → ℂ) →ₗ[ℂ] (X → ℂ),
      (∀ K p t,G K (slotPerm p t)=G K t) ∧
      (∀ H K f g',IsGibbsGrade U γ H f → IsGibbsGrade U γ K g' →
        Integrable (fun x => conj (f x)*g' x) γ ∧
        (∫ x,conj (f x)*g' x ∂γ)=((L+1).factorial:ℂ)*∑ a,conj (H a)*G K a) ∧
      ∀ K,(∀ p t,K (slotPerm p t)=K t) →
        (∑ a,‖G K a-K a+3*(ε:ℂ)*∑ s : LegPair (L+1),twoLegAction U⁻¹ s K a‖^2)≤
          (ε^2*Real.exp (C*((b:ℝ)+1)^4))^2*∑ a,‖K a‖^2 :=
  orthogonal_two_leg_expansion hν hg he hs hb hc small
end

section
-- R20 §2 between (174) and (175), R21 §2 step 4.
open scoped ComplexConjugate
open Finset
variable {n M L b : ℕ} [NeZero M] {ν g ε C : ℝ}
    (hν : 0< ν) (hg : 0≤ g) (he : 0≤ ε) (hs : 3*ε< ν^4)
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "γ" => gibbs n M ν g ε
local notation "V" => slabVolume n M
local notation "X" => Fin (L+1) → J

example {H K : X → ℂ} {a f : Ph → ℂ} (ha : IsGibbsGrade U γ H a) (hf : IsGibbsGrade U γ K f) :
    (∫ x,conj (a x)*((generator ν g ε 0 (Complex.re ∘ f) x:ℂ)+
        (generator ν g ε 0 (Complex.im ∘ f) x:ℂ)*Complex.I) ∂γ)=
      ∫ x,∑ j,∑ i,(energyDriftMatrix U j i:ℂ)*
        (conj (energyPartial U⁻¹ i a x)*energyPartial U⁻¹ j f x) ∂γ :=
  (orthogonal_generator_pair hν hg he hs ha hf).2.2

example (K : X → ℂ) (hk : ∀ p t,K (slotPerm p t)=K t) (i : J) (x : Ph) :
    fderiv ℝ (energyAppellTensor U γ K) x (decodeEnergy U⁻¹ (Pi.single i 1)) =
      ((L+1:ℕ):ℂ)*energyAppellTensor U γ (fun t => K (slotCons i t)) x := by
  letI := gibbs_probability (n:=n) (M:=M) hν hg he
  exact energy_tensor_gradient hν hg he hs γ K hk i x

example (z : symmetricDegrees J (L+1)) :
    (∑ i,∑ a,‖(lowerSlice z i).val a‖^2)=(∑ a,(a.1.val:ℝ)*‖z.val a‖^2) :=
  lower_slice_square z

example (hb : L+1≤ b) (hc : max 0 (degreeExponent ν g)≤ C)
    (small : ε*Real.exp (C*((b:ℝ)+1)^4)≤1/10)
    (K : X → ℂ) (hk : ∀ p t,K (slotPerm p t)=K t)
    {f : Ph → ℂ} (hf : IsGibbsGrade U γ K f) :
    let e := fun i x => ((L+1:ℕ):ℂ)*energyAppellTensor U γ (fun t => K (slotCons i t)) x -
      energyPartial U⁻¹ i f x
    (∀ i,e i ∈ phasePolys n M (L-1) ∧ (L=0 → e i=0) ∧
      Integrable (fun x => ‖e i x‖^2) γ) ∧
    (∑ i,∫ x,‖e i x‖^2 ∂γ)/V ≤
      (L:ℝ)*(ε*Real.exp (gradeExponent ν g*(((L+1:ℕ):ℝ)+1)^2))^2*
        ((∑ a,‖K a‖^2)/V) :=
  grade_gradient_error hν hg he hs hb hc small K hk hf

local notation "d" => (L+1+1:ℕ)
example (hb : d≤ b) (hc : max 0 (degreeExponent ν g)≤ C)
    (small : ε*Real.exp (C*((b:ℝ)+1)^4)≤1/10)
    {H K : (Fin d → J) → ℂ} (hh : ∀ p t,H (slotPerm p t)=H t)
    (hk : ∀ p t,K (slotPerm p t)=K t)
    {a f p q : Ph → ℂ} (ha : IsGibbsGrade U γ H a) (hf : IsGibbsGrade U γ K f)
    (i r : J) (hp : IsGibbsGrade U γ (fun t => H (slotCons i t)) p)
    (hq : IsGibbsGrade U γ (fun t => K (slotCons r t)) q) :
    (∫ x,conj (energyPartial U⁻¹ i a x)*energyPartial U⁻¹ r f x ∂γ) =
      (d:ℂ)^2*(∫ x,conj (p x)*q x ∂γ)+
      ∫ x,conj (energyPartial U⁻¹ i a x-d*p x)*(energyPartial U⁻¹ r f x-d*q x) ∂γ :=
  (orthogonal_gradient_split hν hg he hs hb hc small hh hk ha hf i r hp hq).2.2

example (hb : d≤ b) (hc : max 0 (degreeExponent ν g)≤ C)
    (small : ε*Real.exp (C*((b:ℝ)+1)^4)≤1/10)
    {K : (Fin d → J) → ℂ} (hk : ∀ p t,K (slotPerm p t)=K t)
    {f : Ph → ℂ} (hf : IsGibbsGrade U γ K f) :
    ∃ p : J → Ph → ℂ,
      (∀ i,IsGibbsGrade U γ (fun t => K (slotCons i t)) (p i) ∧
        Integrable (fun x => ‖energyPartial U⁻¹ i f x-d*p i x‖^2) γ) ∧
      (∑ i,(∫ x,‖energyPartial U⁻¹ i f x-d*p i x‖^2 ∂γ)/V) ≤
        (2*(d:ℝ)^2+2*((L+1:ℕ):ℝ))*
        (ε*Real.exp (gradeExponent ν g*((d:ℝ)+1)^2))^2*((∑ t,‖K t‖^2)/V) :=
  orthogonal_gradient_power hν hg he hs hb hc small hk hf
end

section
-- R20 (175), first line, under the common highest-degree condition.
open scoped ComplexConjugate
open Finset
variable {n M k b : ℕ} [NeZero M] {ν g ε C : ℝ}
    (hν : 0< ν) (hg : 0≤ g) (he : 0≤ ε) (hs : 3*ε< ν^4)
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "γ" => gibbs n M ν g ε
local notation "X" => Fin (k+1) → J
local notation "S" => symmetricTensors J (k+1)

example (x : J → ℝ) :
    (∑ i,((energyDriftMatrix U *ᵥ x) i)^2)≤(4*forwardCost ν g)^2*∑ i,x i^2 :=
  energy_drift_bound hν hg he hs x

example (h : Fin (k+1)) (f : LegPair (k+1) → ℂ) :
    (∑ s : LegPair (k+1) with h ∉ s.val,f s)=∑ t : LegPair k,f (skipPair h t) :=
  sum_skip_pairs h f

example (K : X → ℂ) (a : X) :
    diagonalDriftApprox U U⁻¹ ε K a=
      (∑ h,∑ r,(energyDriftMatrix U r (a h):ℂ)*K (Function.update a h r))-
      3*(ε:ℂ)*∑ s : LegPair (k+1),twoLegAction U⁻¹ s
        (fun t => ∑ h : Fin (k+1) with h ∉ s.val,
          ∑ r,(energyDriftMatrix U r (t h):ℂ)*K (Function.update t h r)) a := rfl

example (H K : S) :
    (∑ a,conj (H.val a)*diagonalDriftApprox U U⁻¹ ε K.val a)=
      ((k+1:ℕ):ℂ)*∑ r,∑ i,(energyDriftMatrix U r i:ℂ)*
        (∑ t,conj (H.val (slotCons i t))*tailApprox U⁻¹ ε K.val r t) :=
  diagonal_drift_pair U U⁻¹ ε H.property K.property

example (hb : k+1≤ b) (hc : driftExponent ν g≤ C)
    (small : ε*Real.exp (C*((b:ℝ)+1)^4)≤1/10)
    {H K : X → ℂ} (hh : ∀ p t,H (slotPerm p t)=H t) (hk : ∀ p t,K (slotPerm p t)=K t)
    {a f : Ph → ℂ} (ha : IsGibbsGrade U γ H a) (hf : IsGibbsGrade U γ K f) :
    ‖(∫ x,conj (a x)*equilibriumAction ν g ε f x ∂γ)/((k+1).factorial:ℂ)-
      ∑ t,conj (H t)*diagonalDriftApprox U U⁻¹ ε K t‖≤
      ε^2*Real.exp (C*((b:ℝ)+1)^4)*
        (Real.sqrt (∑ t,‖H t‖^2)*Real.sqrt (∑ t,‖K t‖^2)) :=
  (diagonal_drift_form hν hg he hs hb hc small hh hk ha hf).2

-- Read off the genuine diagonal projection, the Gram normalization,
-- and the uniform coefficient estimate from the very same maps.
example (hb : k+1≤ b) (hc : driftExponent ν g≤ C)
    (small : ε*Real.exp (C*((b:ℝ)+1)^4)≤1/10) :
    ∃ (O : S →ₗ[ℂ] (Ph → ℂ)) (A : (X → ℂ) →ₗ[ℂ] (X → ℂ)) (Q : S →ₗ[ℂ] S),
      (∀ K,IsGibbsGrade U γ K.val (O K)) ∧
      (∀ H K : S,(∫ x,conj (O H x)*O K x ∂γ)=
        ((k+1).factorial:ℂ)*∑ t,conj (H.val t)*A K.val t) ∧
      (∀ K P,(∀ H : S,Integrable (fun x => conj (O H x)*equilibriumAction ν g ε (O K) x) γ ∧
        Integrable (fun x => conj (O H x)*O P x) γ ∧
        (∫ x,conj (O H x)*equilibriumAction ν g ε (O K) x ∂γ)=
          (∫ x,conj (O H x)*O P x ∂γ)) ↔ P=Q K) ∧
      ∀ K : S,Real.sqrt (∑ t,‖A (Q K).val t-diagonalDriftApprox U U⁻¹ ε K.val t‖^2)≤
        ε^2*Real.exp (C*((b:ℝ)+1)^4)*Real.sqrt (∑ t,‖K.val t‖^2) := by
  obtain ⟨O,A,Q,ho,_,pair,proj,bound⟩ :=
    diagonal_drift_first_line (n:=n) (M:=M) hν hg he hs hb hc small
  exact ⟨O,A,Q,ho,fun H K => (pair H K).2,proj,fun K => (bound K).2.2⟩
end

section
-- R20 (175), second line, and the diagonal term of (176).
open scoped ComplexConjugate
open Finset
variable {n M k b : ℕ} [NeZero M] {ν g ε C : ℝ}
    (hν : 0< ν) (hg : 0≤ g) (he : 0≤ ε) (hs : 3*ε< ν^4)
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "γ" => gibbs n M ν g ε
local notation "V" => slabVolume n M
local notation "X" => Fin (k+1) → J
local notation "S" => symmetricTensors J (k+1)
local notation "R" => Real.exp (C*((b:ℝ)+1)^4)

example (K : X → ℂ) (a : X) :
    diagonalApprox U U⁻¹ ε K a=
      (∑ h,driftLeg U h K a)+3*(ε:ℂ)*∑ s : LegPair (k+1),twoLegAction U⁻¹ s
        (fun t => driftLeg U (readLeg s 0) K t+driftLeg U (readLeg s 1) K t) a := by
  simp only [diagonalApprox,harmonicAction,selectedDrift,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    sum_read_legs]

example (hb : k+1≤ b) (hc : diagonalExponent ν g≤ C) (small : ε*R≤1/10) :
    ∃ (O : S →ₗ[ℂ] (Ph → ℂ)) (E : S ≃ₗ[ℂ] S) (Q : S →ₗ[ℂ] S),
      (∀ K,IsGibbsGrade U γ K.val (O K)) ∧
      (∀ K Y,IsDiagonalOutput ν g ε O K Y ↔ Y=Q K) ∧
      (∀ H K,(∫ x,conj (O H x)*O K x ∂γ)=
        ((k+1).factorial:ℂ)*∑ t,conj (H.val t)*(E K).val t) ∧
      ∀ K,cLength (E.symm K).val≤2*cLength K.val ∧
        cLength ((E (Q K)).val-diagonalDriftApprox U U⁻¹ ε K.val)≤ ε^2*R*cLength K.val ∧
        Real.sqrt (∑ t,‖(Q K).val t-diagonalApprox U U⁻¹ ε K.val t‖^2)≤
          ε^2*R*Real.sqrt (∑ t,‖K.val t‖^2) := by
  obtain ⟨O,E,Q,h⟩ := diagonal_drift_second_line (n:=n) (M:=M) hν hg he hs hb hc small
  exact ⟨O,E,Q,h.grade,h.projection,fun H K => (h.gram H K).2,
    fun K => ⟨h.inverse K,h.first K,h.second K⟩⟩

example (i : Site n M) :
    energyDriftMatrix U *ᵥ chartEntry U⁻¹ (.inl i)= -chartEntry U⁻¹ (.inr i) ∧
    (energyDriftMatrix U)ᵀ *ᵥ chartEntry U⁻¹ (.inl i)=chartEntry U⁻¹ (.inr i) :=
  ⟨drift_position_sign hν hg he hs i,transpose_position_sign hν hg he hs i⟩

example (s : LegPair (k+1)) (K : X → ℂ) :
    sameSiteRead U⁻¹ s false false (fun a => ∑ h ∈ s.val,driftLeg U h K a)=
      -sameSiteRead U⁻¹ s true false K-sameSiteRead U⁻¹ s false true K :=
  selected_site_identity hν hg he hs s K

-- The maximum includes both mixed choices. Sum over sites and the
-- untouched coordinates before taking the maximum.
example (K : X → ℂ) (r : ℝ) (hr : 0≤ r) :
    pairAtZero U⁻¹ K≤ r ↔ ∀ s p q,
      Real.sqrt (∑ t,∑ i,‖sameSiteRead U⁻¹ s p q K (t,i)‖^2)/Real.sqrt V≤ r := by
  have e (s : LegPair (k+1)) (p q : Bool) :
      Real.sqrt (∑ t,∑ i,‖sameSiteRead U⁻¹ s p q K (t,i)‖^2)=
        cLength (sameSiteRead U⁻¹ s p q K) := by
    rw [cLength,cMass,Fintype.sum_prod_type]
  simp_rw [e]
  exact ⟨fun h s p q => (same_site_le _ K s p q).trans h,pair_at_zero_le _ K hr⟩

example (hb : k+1≤ b) (hc : diagonalStarExponent ν g≤ C) (small : ε*R≤1/10) :
    ∃ (O : S →ₗ[ℂ] (Ph → ℂ)) (Q : S →ₗ[ℂ] S),
      (∀ K,IsGibbsGrade U γ K.val (O K)) ∧
      (∀ K Y,IsDiagonalOutput ν g ε O K Y ↔ Y=Q K) ∧
      ∀ K,Integrable (fun x => ‖O (Q K) x-O (harmonicTensor U K) x‖^2) γ ∧
        Real.sqrt ((∫ x,‖O (Q K) x-O (harmonicTensor U K) x‖^2 ∂γ)/V)≤
          R*(ε*pairAtZero U⁻¹ K.val+ε^2*(Real.sqrt (∑ t,‖K.val t‖^2)/Real.sqrt V)) := by
  obtain ⟨O,_,Q,h,e⟩ := diagonal_star_comparison (n:=n) (M:=M) hν hg he hs hb hc small
  exact ⟨O,Q,h.grade,h.projection,e⟩
end

section
-- R20 §2 and (176). Expand the norm, coefficient of the rise,
-- reversal, factorial ratio, and the exact lower observable.
open scoped ComplexConjugate
open Finset
variable {n M k b : ℕ} [NeZero M] {ν g ε C : ℝ}
    (hν : 0< ν) (hg : 0≤ g) (he : 0≤ ε) (hs : 3*ε< ν^4)
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "γ" => gibbs n M ν g ε
local notation "V" => slabVolume n M
local notation "S" => symmetricTensors J (k+1)
local notation "T" => symmetricTensors J (k+3)
local notation "R" => Real.exp (C*((b:ℝ)+1)^4)

example (K : S) {f : Ph → ℂ} (hf : IsGibbsGrade U γ K.val f) :
    IsGibbsGrade U γ (fun t =>
      ((∏ j,Sum.elim (fun _ => (1:ℝ)) (fun _ => -1) (t j):ℝ):ℂ)*K.val t)
      (fun x => f (x.1,-x.2)) ∧ ∀ x,f (-x)=(-1:ℂ)^(k+1)*f x :=
  ⟨reverse_grade hf,grade_global_sign hν hg he hf⟩

example (hn : 0< n) (H : S) (K : T) {a f u : Ph → ℂ}
    (ha : IsGibbsGrade U γ H.val a) (hf : IsGibbsGrade U γ K.val f)
    (hu : IsGibbsGrade U γ (complexRaise U⁻¹ (reverseTensor H).val) u) :
    (∫ x,conj (a x)*equilibriumAction ν g ε f x ∂γ)=
      (ε:ℂ)*(∫ x,conj (u x)*f (x.1,-x.2) ∂γ) :=
  descent_reversed_pair hν hg he hn U⁻¹ (physical_energy_root_inverse hν hg he hs).1 ha hf hu

example (H : S) (K : T) :
    ((k+3).factorial:ℂ)*(∑ t,conj (complexRaise U⁻¹ (reverseTensor H).val t)*
      (reverseTensor K).val t)=
    ((k+1).factorial:ℂ)*(∑ t,conj (H.val t)*(leadingReturn U⁻¹ K).val t) := by
  have e := factorial_return_pair U⁻¹ (reverseTensor H) (reverseTensor K)
  rw [reverse_test_pair] at e
  exact e

example (hn : 0< n) {r : ℝ} {O : S →ₗ[ℂ] (Ph → ℂ)} {E : S ≃ₗ[ℂ] S} {Q : S →ₗ[ℂ] S}
    {P : T →ₗ[ℂ] (Ph → ℂ)} {F : T ≃ₗ[ℂ] T} {W : T →ₗ[ℂ] T}
    (lo : DiagonalGradeEstimate U ν g ε r O E Q)
    (hi : DiagonalGradeEstimate U ν g ε r P F W) (K : T)
    {u : Ph → ℂ} (hu : IsGibbsGrade U γ (complexRaise U⁻¹ K.val) u) :
    equilibriumAction ν g ε (P K)=(ε:ℂ) • u+P (W K)+
      O (E.symm ((ε:ℂ) • reverseTensor (weightedReturn U⁻¹ (F (reverseTensor K))))) := by
  have e := true_grade_return hν hg he hn U⁻¹ (physical_energy_root_inverse hν hg he hs).1 lo hi K hu
  unfold afterDiagonal trueReturn at e
  rw [←e]; abel

example (hn : 0< n) {r : ℝ} {O : S →ₗ[ℂ] (Ph → ℂ)} {E : S ≃ₗ[ℂ] S} {Q : S →ₗ[ℂ] S}
    (h : DiagonalGradeEstimate U ν g ε r O E Q) (K : S) (bottom : k+1≤2)
    {u : Ph → ℂ} (hu : IsGibbsGrade U γ (complexRaise U⁻¹ K.val) u) :
    equilibriumAction ν g ε (O K)=(ε:ℂ) • u+O (Q K) := by
  have e := bottom_grades hν hg he hn U⁻¹ (physical_energy_root_inverse hν hg he hs).1
    h.grade ((h.projection K _).mpr rfl) hu bottom
  unfold afterDiagonal at e
  rw [sub_eq_zero,sub_eq_iff_eq_add] at e
  exact e.trans (add_comm _ _)

example (hn : 0< n) (hb : k+1≤ b) (hc : fullGradeExponent ν g≤ C) (small : ε*R≤1/10) :
    ∃ O : S →ₗ[ℂ] (Ph → ℂ), (∀ K,IsGibbsGrade U γ K.val (O K)) ∧
      ∀ K : S, ∃ u : Ph → ℂ,IsGibbsGrade U γ (complexRaise U⁻¹ K.val) u ∧
        Integrable (fun x => ‖equilibriumAction ν g ε (O K) x-
          O (harmonicTensor U K) x-(ε:ℂ)*u x‖^2) γ ∧
        Real.sqrt ((∫ x,‖equilibriumAction ν g ε (O K) x-
          O (harmonicTensor U K) x-(ε:ℂ)*u x‖^2 ∂γ)/V)≤
          R*(ε*pairAtZero U⁻¹ K.val+ε^2*(Real.sqrt (∑ t,‖K.val t‖^2)/Real.sqrt V)) := by
  obtain ⟨O,_,_,h,t⟩ := full_grade_comparison (n:=n) (M:=M) hν hg he hs hn hb hc small
  refine ⟨O,h.grade,fun K => ?_⟩
  obtain ⟨u,p,i,e⟩ := (t K).exists
  exact ⟨u,p,i,e⟩
end

-- R19 (167), R20 (177) and R21 (183), both marked legs inherited.
section
variable {n M k d : ℕ} [NeZero M] {ν g ε : ℝ}
  (hν : 0< ν) (hg : 0≤ g) (he : 0≤ ε) (hs : 3*ε< ν^4)
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "V" => slabVolume n M
local notation "U" => hartreeEnergyRoot n M hν hg he hs

example (K : ComplexSlots J k) : pairAtTime U 0 K=pairAtZero U⁻¹ K :=
  pair_time_zero _ _

example (K : ComplexSlots J k) (h t : ℝ) (ht : 0≤ t) (p : Equiv.Perm (Fin k)) :
    pairAtTime U h (propagateSlots U t (K ∘ slotPerm p))≤ pairAtTime U (t+h) K := by
  rw [propagate_perm,pair_time_perm]
  exact pair_time_propagate hν hg he hs ht h K

example {R : ℝ} (hR : 0< R) (b : I → ℝ → ℝ)
    (hb : ∀ i,MemLp (b i) 2 (volume.restrict (Icc (0:ℝ) R))) :
    (∑ x : J × J × J,(∫ t in Icc (0:ℝ) R,∑ i,b i t*
      (initialReading U t i x.1*initialReading U t i x.2.1*initialReading U t i x.2.2))^2)≤
    ∫ z,∑ i,∑ j,(b i z.1*b j z.2)*lagCov U (z.1-z.2) i j ^ 3
      ∂(volume.restrict (Icc (0:ℝ) R)).prod (volume.restrict (Icc (0:ℝ) R)) :=
  stationary_three_integral hν hg he hs hR hb

example {R C D H h : ℝ} (hR : 0< R) (hc : 0≤ C)
    (decay : ∀ t ∈ Icc (0:ℝ) R,positionMaximum U U⁻¹ t≤ C*(1+t)^(-((7:ℝ)/6)))
    (w : ℝ → ℂ) (hw : MemLp w 2 (volume.restrict (Icc (0:ℝ) R)))
    (hp : 0≤ h) (hr : h≤ D-R) (e : MarkLayout k d) (c : Fin 2 → Bool)
    (K : ComplexSlots J (k+1)) (prev : ∀ u ∈ Icc (0:ℝ) D,pairAtTime U u K≤ H) :
    (∑ z,‖timedRead U h (skipMark (skipMark (skipMark e))) c
      (∫ t in Icc (0:ℝ) R,w t • NormedSpace.exp (t • harmonicOperator U (k+2))
        (rawRise U⁻¹ K)) z‖^2)/V≤12*(C*(1/ν^2)^2)*(∫ t in Icc (0:ℝ) R,‖w t‖^2)*H^2 := by
  rw [←layer_exponential]
  exact inherited_time_square hν hg he hs hR hc decay hw hp hr e c K prev
end

example {ν B A : ℝ} (hν : 0< ν) (hb : 0≤ B) (ha : 0≤ A) :
    ∃ E L : ℝ,0< E ∧ 3*E< ν^4 ∧ 0< L ∧
    ∀ (n M : ℕ) [NeZero M],(n:ℝ)≤ A*M →
    ∀ (ε : ℝ) (he : 0≤ ε),ε≤ E → ∀ hs : 3*ε< ν^4,
      let U := hartreeEnergyRoot n M hν (by norm_num : (0:ℝ)≤1) he hs
      ∀ R D H h : ℝ,0< R → R≤ B*n → 0≤ h → h≤ D-R →
      ∀ w : ℝ → ℂ,MemLp w 2 (volume.restrict (Icc (0:ℝ) R)) →
        (∀ᵐ t ∂volume.restrict (Icc (0:ℝ) R),‖w t‖≤1) →
      ∀ (k d : ℕ) (e : MarkLayout k d) (p : Equiv.Perm (Fin (k+3))) (c : Fin 2 → Bool)
        (K : ComplexSlots (SlabCoord (Site n M)) (k+1)),
        (∀ u ∈ Icc (0:ℝ) D,pairAtTime U u K≤ H) →
        Real.sqrt (∑ z,‖timedRead U h ((skipMark (skipMark (skipMark e))).trans p) c
          (layerIntegral U R w (rawRise U⁻¹ K ∘ slotPerm p)) z‖^2)/Real.sqrt (slabVolume n M)≤
          L*Real.sqrt R*H :=
  uniform_inherited_read hν hb ha

-- R10 (83), R20 (177) and R21 (183). Check the actual momentum
-- sign, degree, normalization, phase and time windows.
section
variable {n M j : ℕ} [NeZero M] {ν g ε : ℝ}
  (hν : 0< ν) (hg : 0≤ g) (he : 0≤ ε) (hs : 3*ε< ν^4)
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "V" => slabVolume n M

example (i j : I) (u : ℝ) :
    deriv (fun s => positionReading U U⁻¹ (u-s) j i) 0=
      oneCoefficientFlow U u (energyPositionRow U⁻¹ i) (.inr j) := by
  have e := backward_initial_momentum hν hg he hs i j u
  rw [momentum_row_dot] at e
  exact e

example {D C t h : ℝ} (ht : 0≤ t) (hp : 0≤ h) (win : t+h≤ D) (hc : 0< C)
    (decay : ∀ r ∈ Icc (0:ℝ) D,positionMaximum U U⁻¹ r≤ C*(1+r)^(-((7:ℝ)/6)))
    (p : Bool) (i j : I) :
    |readingRowAt U h p j ⬝ᵥ initialReading U t i|≤ newLegCost ν g C*(1+(t+h))^(-((14:ℝ)/13)) := by
  rw [new_leg_shift]
  exact new_leg_entry_bound hν hg he hs (add_nonneg ht hp) hc.le
    (fun r hr => decay r ⟨hr.1,hr.2.trans win⟩) p i j

example (K : ComplexSlots J 2) {G : ℝ} (p : 0≤ G)
    (op : ∀ z : J → ℂ,(∑ y,‖∑ x,z x*K ![x,y]‖^2)≤ G^2*∑ x,‖z x‖^2) :
    Real.sqrt (∑ v,‖K v‖^2)/Real.sqrt V≤ Real.sqrt 2*G :=
  quadratic_matrix_size K p op

example (R : ℕ → ℝ) (w : ℕ → ℝ → ℂ) (K : ComplexSlots J 2) :
    layerPred j+1=2*j+2 ∧
    layerY U R w K (j+1)=
      ∫ t in Icc (0:ℝ) (R j),w j t • NormedSpace.exp
        (t • harmonicOperator U (layerPred (j+1)))
        (complexRaise U⁻¹ (layerY U R w K j)) :=
  ⟨layer_degree j,layer_recursion U R w K j⟩

example {D c : ℝ} (control : LayerControl U D c) (K : ComplexSlots J 2) (hj : 0< j)
    (R : ℕ → ℝ) (w : ℕ → ℝ → ℂ) (dur : ∀ i< j,1≤ R i)
    (mem : ∀ i< j,MemLp (w i) 2 (volume.restrict (Icc (0:ℝ) (R i))))
    (unit : ∀ i< j,∀ᵐ t ∂volume.restrict (Icc (0:ℝ) (R i)),‖w i t‖≤1)
    (win : (∑ i ∈ Finset.range j,R i)≤ D) :
    let m := ∏ i ∈ Finset.range j,Real.sqrt (R i)
    let r := ((Finset.range j).image R).min'
      ((Finset.nonempty_range_iff.mpr hj.ne').image R)
    layerSize (layerY U R w K j)+layerSize (complexRaise U⁻¹ (layerY U R w K j))≤
      Real.exp (c*((j:ℝ)+1)^6)*m*layerSize K ∧
    ∀ h ∈ Icc (0:ℝ) (D-∑ i ∈ Finset.range j,R i),
      pairAtTime U h (layerY U R w K j)≤
        13*Real.exp (c*((j:ℝ)+1)^6)*m/Real.sqrt r*layerSize K :=
  minimum_windows control K hj dur mem unit win

example {D c C r : ℝ} (hn : 0< n) (control : LayerControl U D c) (K : ComplexSlots J 2)
    (R : ℕ → ℝ) (w : ℕ → ℝ → ℂ) (hj : 0< j) (hr : 0< r)
    (windows : layerWindows R w r j) (win : (∑ i ∈ Finset.range j,R i)≤ D)
    (hc : fullGradeExponent ν g≤ C) (small : ε*Real.exp (C*((2:ℝ)*j+3)^4)≤1/10) :
    let S := symmetricTensors J (layerPred j+1)
    ∃ (Y : S) (O : S →ₗ[ℂ] (Phase n M → ℂ)) (u : Phase n M → ℂ),
      Y.val=layerY U R w K j ∧ IsGibbsGrade U (gibbs n M ν g ε) (complexRaise U⁻¹ Y.val) u ∧
      Real.sqrt (testPower ν g ε (equilibriumAction ν g ε (O Y)-
        O (harmonicTensor U Y)-(ε:ℂ) • u))≤
        Real.exp (C*((2:ℝ)*j+3)^4)*
          (layerFactor c j*laterProduct R j*layerSize K)*ε*
          ((if j=1 then markIntegral (R 0) (w 0)
            else markIntegral (R 0) (w 0)+timeSize (R 0) (w 0)/Real.sqrt r)+
            ε*timeSize (R 0) (w 0)) := by
  obtain ⟨Y,O,_,_,eq,_,u,⟨p,_,b⟩,_⟩ :=
    layer_grade_error hν hg he hs hn control K hj hr windows win hc small
  exact ⟨Y,O,u,eq,by rw [eq]; exact p,b⟩
end

example {ν B A : ℝ} (hν : 0< ν) (hb : 0≤ B) (ha : 0≤ A) :
    ∃ E c : ℝ,0< E ∧ 3*E< ν^4 ∧ 0< c ∧
    ∀ (n M : ℕ) [NeZero M],(n:ℝ)≤ A*M →
    ∀ (ε : ℝ) (he : 0≤ ε),ε≤ E → ∀ hs : 3*ε< ν^4,
      let U := hartreeEnergyRoot n M hν (by norm_num : (0:ℝ)≤1) he hs
      ∀ (K : ComplexSlots (SlabCoord (Site n M)) 2) (j : ℕ) (R : ℕ → ℝ)
        (w : ℝ → ℂ) (ξ : ℝ),0< j → 0< R 0 → R 0≤ B*n →
        (∑ i ∈ (Finset.range j).erase 0,R i)≤ n →
        (∀ i ∈ Set.Ico 1 j,1≤ R i) → AntitoneOn R (Set.Ico 1 j) →
        MemLp w 2 (volume.restrict (Icc (0:ℝ) (R 0))) →
        let Y := layerY U R (paperWeights R w ξ) K j
        let P := laterProduct R j
        let a := ∫ t in Icc (0:ℝ) (R 0),‖w t‖*(1+t)^(-((14:ℝ)/13))
        let d := Real.sqrt (∫ t in Icc (0:ℝ) (R 0),‖w t‖^2)
        layerSize Y+layerSize (complexRaise U⁻¹ Y)≤
          Real.exp (c*((j:ℝ)+1)^6)*(P*(d*layerSize K)) ∧
        ∀ h ∈ Icc (0:ℝ) ((B+1)*n-∑ i ∈ Finset.range j,R i),
          pairAtTime U h Y≤ Real.exp (c*((j:ℝ)+1)^6)*
            (P*((if j=1 then a else a+d/Real.sqrt (R (j-1)))*layerSize K)) :=
  macro_layer_estimate hν hb ha

-- R20 (178) and R21 (181), (184). Check the sign of the phase,
-- the physical volume, the reversed bracket, both endpoints, the
-- actual generator remainder, and the products at unequal depths.
section
variable {n M k : ℕ} [NeZero M] (hn : 0< n) {ν g ε : ℝ}
  (hν : 0< ν) (hg : 0≤ g) (he : 0≤ ε) (hs : 3*ε< ν^4) (ξ T : ℝ)
local notation "J" => SlabCoord (Site n M)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "V" => slabVolume n M
local notation "γ" => gibbs n M ν g ε
local notation "O" => physicalGrade hν hg he U
local notation "F" => sourceRead ν g ε T ξ

example (f : Phase n M → ℂ) :
    F f=(∫ x,(∫ t in Ioc (0:ℝ) T,(trueSource ν g ε t x:ℂ)*
      Complex.exp (((ξ*t:ℝ):ℂ)*Complex.I))*f (momentumReverse x) ∂γ)/(V:ℂ) := rfl

example {r : ℝ} (hr : 0< r) (x : ComplexSlots J (k+1)) :
    let y := ∫ t in Icc (0:ℝ) r,(((1-t/r:ℝ):ℂ)*portPhase ξ t) • propagateSlots U t x
    harmonicAction U y+((ξ:ℂ)*Complex.I) • y=
      (r:ℂ)⁻¹ • (∫ t in Icc (0:ℝ) r,portPhase ξ t • propagateSlots U t x)-x :=
  triangle_generator U hr ξ x

example (ht : 0≤ T) {f : Phase n M → ℂ} (hf : Function.HasTemperateGrowth f) :
    F (equilibriumAction ν g ε f)+((ξ:ℂ)*Complex.I)*F f=
      (portPhase ξ T*truePair ν g ε f T-truePair ν g ε f 0)/(V:ℂ) :=
  source_read_parts hν hg he hn ξ ht hf

example (hk : 2≤ k) (y : symmetricTensors J (k+1)) :
    truePair ν g ε (O y.val) 0=0 :=
  grade_initial_pair hν hg he hk (physical_grade_spec hν hg he U y.val)

example (ht : 0≤ T) {f : Phase n M → ℂ} (hf : MemLp f 2 γ) :
    ‖F f‖≤ Real.sqrt (T/((n:ℝ)+1))*Real.sqrt ((∫ x,‖f x‖^2 ∂γ)/V) :=
  source_read_bound hν hg he hn ξ ht hf

example (R : ℕ → ℝ) (w : ℝ → ℂ) (K : ComplexSlots J 2) (j : ℕ) :
    let a := paperWeights R w ξ
    let y := layerY U R a K (j+1)
    remainderRead hν hg he ξ hs R w K T j=
      F (equilibriumAction ν g ε (O y)-O (harmonicAction U y)-
        (ε:ℂ) • O (complexRaise U⁻¹ y)) := rfl

example {B : ℝ} {b w : ℝ → ℂ} (R : ℕ → ℝ)
    (hw : MemLp w 2 (volume.restrict (Icc (0:ℝ) (R 0))))
    (hb : Integrable b) (hk : ∀ r,B≤ r → (∫ η : ℝ,portPhase η r*b η)=0)
    {v : ℝ → ComplexSlots J 2} (hv : ∀ i,IntegrableOn (fun t => v t i) (Ioi 0)) :
    let z := fun η => b η*terminalSum hν hg he (η/n) hs R w
      (frequencyInput n M (Ioi 0) v η) (B*n) k
    Integrable z ∧ (∫ η,z η)=0 :=
  terminal_sum_cancellation hν hg he hn hs R hw
    (late_frequency_input hn hb hk measurableSet_Ioi (fun _ h => le_of_lt h) hv) k

example (c a d : ℝ) (R : ℕ → ℝ) :
    let q := fun j => ∏ i ∈ Finset.range j,if i=0 then 1 else ε*Real.sqrt (R i)
    let C := fun j : ℕ => Real.exp (c*((j:ℝ)+1)^6)
    macroSumCost c ε R a d k=C 1*ε*d+
      (∑ i ∈ Finset.range (k-1),C (i+2)*(d/Real.sqrt (R (i+1))*q (i+1)+
        (a+d/Real.sqrt (R (i+1))+ε*d)*q (i+2)))+C (k+1)*d*q k := rfl

example (R : ℕ → ℝ) (w : ℝ → ℂ) (K : ComplexSlots J 2) :
    appellStart hν hg he ξ hs R w K T=
      F (energyAppellTensor U γ (complexRaise U⁻¹
        (layerIntegral U (R 0) (fun t => w t*portPhase ξ t) (complexRaise U⁻¹ K)))) := rfl
end

section
open Filter Finset Asymptotics
open scoped Topology

-- Paper k = windowCount n + 1. Both sides of the first crossing matter.
example (n : ℕ) :
    (3/2:ℝ)*Real.log n≤∑ i ∈ Finset.range (windowCount n),2*(7/5:ℝ)^i := window_reaches n

example {n j : ℕ} (h : j< windowCount n) :
    (∑ i ∈ Finset.range j,2*(7/5:ℝ)^i)<(3/2:ℝ)*Real.log n := window_minimal h

example (B : ℝ) {n i : ℕ} (hn : 0< n) (hi : i< windowCount n) :
    Real.exp (-2)*(n:ℝ)^((2:ℝ)/5)≤ n*Real.exp (-2*(7/5:ℝ)^i) := by
  rw [neg_mul]
  exact growing_duration_lower B hn hi

example : (fun n : ℕ => (windowCount n:ℝ)+1) =O[atTop]
    (fun n => Real.log (Real.log n)) := cutoff_log_log

example {C H : ℝ} (hc : 0≤ C) :
    ∀ᶠ n : ℕ in atTop,∀ ε : ℝ,0≤ ε → ε*Real.sqrt n≤ H →
      ε*Real.exp (C*(((2*(windowCount n+1)+4:ℕ):ℝ)+1)^4)≤1/10 :=
  growing_degree_small hc

example (c H : ℝ) :
    Tendsto (fun n : ℕ => Real.exp (c*((windowCount n:ℝ)+3)^6+
      (windowCount n:ℝ)*Real.log H-(1/4:ℝ)*Real.log n)) atTop (𝓝 0) :=
  last_ratio_zero c H

example (c : ℝ) {H : ℝ} (hp : 1≤ H) :
    Summable (fun i : ℕ => Real.exp
      (c*((i:ℝ)+3)^6+((i:ℝ)+2)*Real.log H+(5-3*(7/5:ℝ)^i)/2)) := by
  have h := growing_majorant_summable c hp
  rw [funext (growing_majorant_exp c (zero_lt_one.trans_le hp))] at h
  exact h

-- The complete weighted integral. No cutoff or smallness budget in the hypotheses.
example {ν B A H : ℝ} (hν : 0< ν) (hb : 0< B)
    (ha : 0≤ A) (hp : 1≤ H) :
    ∃ L : ℝ,0< L ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (M : ℕ) [NeZero M],(n:ℝ)≤ A*M →
    ∀ (ε : ℝ) (he : 0≤ ε),ε*Real.sqrt n≤ H →
    ∃ hs : 3*ε< ν^4,∀ (w b : ℝ → ℂ),
      MemLp w 2 (volume.restrict (Icc (0:ℝ) (B*n))) →
      Integrable b → (∀ r,B≤ r → (∫ η : ℝ,portPhase η r*b η)=0) →
    ∀ (s : Set ℝ) (v : ℝ → ComplexSlots (SlabCoord (Site n M)) 2) (G : ℝ),
      MeasurableSet s → (∀ t ∈ s,0≤ t) → (∀ i,IntegrableOn (fun t => v t i) s) →
      0≤ G → (∀ η (x : SlabCoord (Site n M) → ℂ),
        cMass (fun y => ∑ i,x i*frequencyInput n M s v η ![i,y])≤ G^2*cMass x) →
      let f := fun η => b η*appellStart hν (by norm_num : (0:ℝ)≤1) he (η/n) hs
        (growingWindows B n) w (frequencyInput n M s v η) (B*n)
      Integrable f ∧ ‖∫ η,f η‖≤ L*(∫ η,‖b η‖)*G*
        (timeSize (B*n) w/Real.sqrt n+markIntegral (B*n) w) :=
  macro_weight_estimate hν hb ha hp

example {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0< ν) (hg : 0≤ g)
    (he : 0≤ ε) (hs : 3*ε< ν^4) (ξ T : ℝ) (R : ℕ → ℝ) (w : ℝ → ℂ)
    (K : ComplexSlots (SlabCoord (Site n M)) 2) (p : ℕ) :
    retainedRead hν hg he hs ξ T R w K p=
      appellStart hν hg he ξ hs R w K T-incomingRead hν hg he ξ hs R w K T 1+
        ∑ i ∈ Finset.range p,(ε:ℂ)^i*(averageRead hν hg he ξ hs R w K T (i+1)+
          remainderRead hν hg he ξ hs R w K T (i+1)) := rfl

example {ν B A H L G : ℝ} (hν : 0< ν) (hb : 0< B) (ha : 0≤ A) (hp : 1≤ H) (gp : 0≤ G)
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (x : ∀ j,SignedInput ν B A H L G (n j)) :
    Tendsto (fun p => limsup (fun j => ‖∫ η,signedTail hν (x j) p η‖) atTop)
      atTop (𝓝 0) := signed_tail_limit hν hb ha hp gp hn x
end

section
open Filter
open scoped Topology ComplexConjugate

-- R21 (181). Keep both raises, the untruncated true source and η/n.
example {n M : ℕ} [NeZero M] {ν g ε T : ℝ} (hν : 0< ν) (hg : 0≤ g)
    (he : 0≤ ε) (hs : 3*ε< ν^4) (b : ℝ → ℂ)
    (K : ℝ → ComplexSlots (SlabCoord (Site n M)) 2) (s : ℝ) :
    let U := hartreeEnergyRoot n M hν hg he hs
    signedTimeDensity hν hg he hs b K T s=
      ∫ η,b η*(portPhase (η/n) s*sourceRead ν g ε T (η/n)
        (energyAppellTensor U (gibbs n M ν g ε)
          (complexRaise U⁻¹ (propagateSlots U s (complexRaise U⁻¹ (K η)))))) := rfl

example {n M : ℕ} [NeZero M] {ν g ε T : ℝ} (hν : 0< ν) (hg : 0≤ g)
    (he : 0≤ ε) (hn : 0< n) (hs : 3*ε< ν^4) (ht : 0≤ T) (b : ℝ → ℂ)
    (K : ℝ → ComplexSlots (SlabCoord (Site n M)) 2)
    (h : ∀ v,LatePhaseZero b n T (fun η => K η v)) {w : ℝ → ℂ}
    (hw : MemLp w 2 (volume.restrict (Icc (0:ℝ) T))) :
    (∫ η,densityFrequency hν hg he hs T w b K η)=
      ∫ s in Icc (0:ℝ) T,w s*signedTimeDensity hν hg he hs b K T s :=
  (time_density_identity hν hg he hn hs b K ht h hw).2.2

example (δ : ℝ) (n : ℕ) : shortEnd δ n=(n:ℝ)^(1-δ) ∧
    shortDuration δ n=(n:ℝ)^(1-δ/2) := ⟨rfl,rfl⟩

example (z : ℂ) : conj z/‖z‖*z=(‖z‖:ℂ) := cancelling_phase_mul z

example {n : ℕ} (hn : 0< n) {T : ℝ} (le : (n:ℝ)^((9:ℝ)/10)≤ T) :
    Real.sqrt (∫ t in Icc ((n:ℝ)^((9:ℝ)/10)) T,markDecay t^2)≤1/Real.sqrt n :=
  long_decay_scale hn le

example (n : ℕ) (j : ℝ → ℂ) (x : ℝ) :
    macroLong n j x=if (n:ℝ)^((9:ℝ)/10)≤ n*x then (n:ℂ)*j ((n:ℝ)*x) else 0 := by
  by_cases h : (n:ℝ)^((9:ℝ)/10)≤ n*x <;> simp [macroLong,densityCut,Set.indicator,h]

variable {ν B A H L G : ℝ}

example (hν : 0< ν) (hb : 0< B) (ha : 0≤ A)
    (lp : 0≤ L) (gp : 0≤ G) (hp : 0≤ H) {δ : ℝ} (hd : 0< δ) (lt : δ<1)
    {m : ℕ} (depth : (1-δ)/2< δ/4*m) :
    ∃ e : ℕ → ℝ,Tendsto e atTop (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop,
      ∀ x : DensityInput ν B A H L G n,
      (∫ t in Icc 0 (shortEnd δ n),‖x.density hν t‖)≤ e n :=
  short_density_mass hν hb ha lp gp hp hd lt depth

example (hν : 0< ν) (hb : 0< B) (ha : 0≤ A)
    (lp : 0≤ L) (gp : 0≤ G) (hp : 1≤ H) :
    ∃ C : ℝ,0≤ C ∧ ∃ e : ℕ → ℝ,Tendsto e atTop (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop,
      ∀ y : DensityInput ν B A H L G n,
      let j := y.density hν
      let g := macroLong n j
      let m := volume.restrict (Icc (0:ℝ) B)
      (∫ t in Icc (densityCut n) (B*n),‖j t‖^2)≤ C^2/n ∧
      MemLp g 2 m ∧ (∫ x,‖g x‖^2 ∂m)≤ C^2 ∧
      Integrable (fun x => (n:ℂ)*j ((n:ℝ)*x)-g x) m ∧
      (∫ x,‖(n:ℂ)*j ((n:ℝ)*x)-g x‖ ∂m)≤ e n ∧
      ∀ E : Set ℝ,MeasurableSet E → E ⊆ Icc 0 (B*n) →
        (∫ t in E,‖j t‖)≤ e n+C*Real.sqrt (volume.real E/n) :=
  macro_density_conclusion hν hb ha lp gp hp

example (hν : 0< ν) (hb : 0< B) (ha : 0≤ A)
    (lp : 0≤ L) (gp : 0≤ G) (hp : 1≤ H)
    {N : ℕ → ℕ} (hn : Tendsto N atTop atTop)
    (y : ∀ i,DensityInput ν B A H L G (N i)) (E : ℕ → Set ℝ)
    (ms : ∀ᶠ i in atTop,MeasurableSet (E i) ∧ E i ⊆ Icc 0 (B*N i))
    (small : Tendsto (fun i => volume.real (E i)/N i) atTop (𝓝 0)) :
    Tendsto (fun i => ∫ t in E i,‖(y i).density hν t‖) atTop (𝓝 0) :=
  sublinear_density_mass hν hb ha lp gp hp hn y E ms small

example (ι : Type*) [Fintype ι]
    (hν : 0< ν) (hb : 0< B) (ha : 0≤ A) (lp : 0≤ L) (gp : 0≤ G) (hp : 1≤ H)
    {K : ℝ} (kp : 0≤ K) :
    ∃ C : ℝ,0≤ C ∧ ∃ e : ℕ → ℝ,Tendsto e atTop (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop,
      ∀ y : ι → DensityInput ν B A H L G n,∀ z : ι → ℂ,(∀ i,‖z i‖≤ K) →
      TimeDensityBounds B n C (e n) (fun t => ∑ i,z i*(y i).density hν t) :=
  finite_input_density ι hν hb ha lp gp hp kp

example (hν : 0< ν) (hb : 0< B) (ha : 0≤ A)
    (lp : 0≤ L) (gp : 0≤ G) (hp : 1≤ H)
    {N : ℕ → ℕ} (hn : Tendsto N atTop atTop)
    (y : ∀ i,DensityInput ν B A H L G (N i)) (limit : (ℝ → ℂ) → ℂ)
    (conv : ∀ a : ℝ → ℂ,Continuous a →
      Tendsto (fun i => ∫ x in Icc (0:ℝ) B,a x*((N i:ℂ)*(y i).density hν ((N i:ℝ)*x)))
        atTop (𝓝 (limit a))) :
    ∃ v : ℝ → ℂ,MemLp v 2 (volume.restrict (Icc (0:ℝ) B)) ∧
      ∀ a : ℝ → ℂ,Continuous a → limit a=∫ x in Icc (0:ℝ) B,a x*v x :=
  weak_input_density hν hb ha lp gp hp hn y limit conv
end

-- R13 (111) and R15 (130) inside R21 (181).
section
open Finset Filter
open scoped Topology
variable {ν g ε A B H L G : ℝ} {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ

example (V : Mat) (x : Phase n M) :
    (1/2:ℂ)*(∑ a,∑ b,faceInitial a b*
      ((energyChart V x a:ℂ)*energyChart V x b-if a=b then 1 else 0))=(sigma x.2:ℂ) :=
  face_initial_sigma V x

example (hν : 0< ν) (hg : 0≤ g) (he : 0≤ ε) (hs : 3*ε< ν^4) (ξ : ℝ) :
    PairBound (faceHessian (hartreeEnergyRoot n M hν hg he hs) ξ) (1/2) :=
  face_hessian_bound hν hg he hs ξ

example (hν : 0< ν) (hg : 0≤ g) (he : 0≤ ε) (hs : 3*ε< ν^4) (η : ℝ) (z : J → ℝ) :
    let V := hartreeEnergyRoot n M hν hg he hs
    wickTwo (faceHessian V (η/n)) z=
      ∫ t in Ioi 0,portPhase (η/n) t*wickTwo (transportedHessian V faceInitial t) z :=
  face_wick_integral hν hg he hs _ z

example (V : Mat) (F : J → J → ℂ) (η : ℝ) (z : J → ℝ) :
    wickTwo (bulkHessian V F B (η/n)) z=
      (n:ℂ)⁻¹*∫ t in Ioc 0 (B*n),portPhase (η/n) t*wickTwo (transportedHessian V F t) z :=
  bulk_wick_integral V F B _ z

example (hν : 0< ν) (hg : 0≤ g) (he : 0≤ ε) (hn : 0< n) (hs : 3*ε< ν^4)
    (hb : 0≤ B) (gp : 0≤ G) (F : J → J → ℂ) (op : PairBound F G) (ξ : ℝ) :
    PairBound (bulkHessian (hartreeEnergyRoot n M hν hg he hs) F B ξ) (B*G) :=
  bulk_hessian_bound hν hg he hn hs hb gp op ξ

example (V : Mat) (F : J → J → ℂ) (sym : ∀ a b,F a b=F b a) (t : ℝ) :
    complexRaise V⁻¹ (propagateSlots V t (complexRaise V⁻¹
      (fun v => (1/2:ℂ)*F (v 0) (v 1) : ComplexSlots J 2)))=
      symSlots (∑ i,∑ l,∑ d : Fin 4,
        fourLabelRows V F t i d (.inr l) • attachThree (energyPositionRow V⁻¹ l)
          (rowTensor (fun r : Fin 3 => fourLabelRows V F t i (Equiv.swap 0 d r.succ)))) :=
  labelled_sixth_eq V sym t

example (hν : 0< ν) (x : InputBoard ν A H n M) (c : InputClock B L) (s : ℝ) :
    let V := hartreeEnergyRoot n M hν (by norm_num : (0:ℝ)≤1) x.he x.hs
    (faceDensityInput hν x c).density hν s=
      ∫ η,c.b η*(portPhase (η/n) s*sourceRead ν 1 x.ε (B*n) (η/n)
        (energyAppellTensor V (gibbs n M ν 1 x.ε)
          (symSlots (labelledSixth V (faceHessian V (η/n)) s)))) :=
  congrFun (face_density_labelled hν x c) s

example (hν : 0< ν) (hn : 0< n) (hb : 0≤ B) (x : InputBoard ν A H n M) (c : InputClock B L)
    (F : J → J → ℂ) (sym : ∀ a b,F a b=F b a) (gp : 0≤ G) (op : PairBound F G) :
    let V := hartreeEnergyRoot n M hν (by norm_num : (0:ℝ)≤1) x.he x.hs
    (bulkDensityInput hν x c hn hb F gp op).density hν=
      labelledDensity hν x c (bulkHessian V F B) :=
  bulk_density_labelled hν hn x c hb F sym gp op

example (hν : 0< ν) (hb : 0< B) (ha : 0≤ A) (lp : 0≤ L) (hp : 1≤ H) :
    ∃ C : ℝ,0≤ C ∧ ∃ e : ℕ → ℝ,Tendsto e atTop (𝓝 0) ∧ ∀ᶠ k : ℕ in atTop,
      densityCut k≤ B*k ∧ ∀ m : ℕ,∀ [NeZero m],∀ x : InputBoard ν A H k m,∀ c : InputClock B L,
        let V := hartreeEnergyRoot k m hν (by norm_num : (0:ℝ)≤1) x.he x.hs
        TimeDensityBounds B k C (e k) (labelledDensity hν x c (faceHessian V)) :=
  face_labelled_bounds hν hb ha lp hp

example (hν : 0< ν) (hb : 0< B) (ha : 0≤ A) (lp : 0≤ L) (gp : 0≤ G) (hp : 1≤ H) :
    ∃ C : ℝ,0≤ C ∧ ∃ e : ℕ → ℝ,Tendsto e atTop (𝓝 0) ∧ ∀ᶠ k : ℕ in atTop,
      densityCut k≤ B*k ∧ ∀ m : ℕ,∀ [NeZero m],∀ x : InputBoard ν A H k m,∀ c : InputClock B L,
        ∀ F : SlabCoord (Site k m) → SlabCoord (Site k m) → ℂ,
          (∀ a b,F a b=F b a) → PairBound F G →
          let V := hartreeEnergyRoot k m hν (by norm_num : (0:ℝ)≤1) x.he x.hs
          TimeDensityBounds B k C (e k) (labelledDensity hν x c (bulkHessian V F B)) :=
  bulk_labelled_bounds hν hb ha lp gp hp
end

-- The bath average is taken on referencePath, at each fixed initial state.
section
open Finset
variable {n M k : ℕ} [NeZero M] {ν g ε : ℝ}
    (hν : 0< ν) (hg : 0≤ g) (he : 0≤ ε) (hs : 3*ε< ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "J" => SlabCoord (Site n M)
local notation "ρ" => referenceGibbs U

example : ∀ᵐ w ∂bathLaw M,∀ (x : Phase n M) (t : ℝ) (a : J),
    energyChart U (referencePath U (x,w) t) a=freeEnergyLeg U t a x+noiseEnergyLeg U t a w :=
  reference_energy_path hν hg he hs

example {t : ℝ} (ht : 0≤ t) (a : Fin k → J) (x : Phase n M) :
    Integrable (fun w => energyAppell U ρ a (referencePath U (x,w) t)) (bathLaw M) ∧
    (∫ w,energyAppell U ρ a (referencePath U (x,w) t) ∂bathLaw M)=
      ∑ b,(∏ i,coefficientEntry U t (b i) (a i))*energyAppell U ρ b x :=
  conditional_wick_leg hν hg he hs ht a x

example {t : ℝ} (ht : 0≤ t) (K : ComplexSlots J k) (x : Phase n M) :
    Integrable (fun w => energyAppellTensor U ρ K (referencePath U (x,w) t)) (bathLaw M) ∧
    (∫ w,energyAppellTensor U ρ K (referencePath U (x,w) t) ∂bathLaw M)=
      energyAppellTensor U ρ (propagateSlots U t K) x :=
  ⟨harmonic_wick_integrable hν hg he hs ht K x,
    congrFun (harmonic_wick_transition hν hg he hs ht K) x⟩

example (η : ℝ) (x : Phase n M) :
    let f := fun s => portPhase (η/n) s*
      (∫ w,(sigma (referencePath U (x,w) s).2:ℂ) ∂bathLaw M)
    IntegrableOn f (Ioi 0) ∧
    (∫ s in Ioi 0,f s)=energyAppellTensor U ρ (halfSlots (faceHessian U (η/n))) x :=
  harmonic_face_input hν hg he hs η x

example (H : J → J → ℂ) (B η : ℝ) (x : Phase n M) :
    let f := fun s => portPhase (η/n) s*
      (∫ w,wickTwo H (energyChart U (referencePath U (x,w) s)) ∂bathLaw M)
    IntegrableOn f (Ioc 0 (B*n)) ∧
    (n:ℂ)⁻¹*(∫ s in Ioc 0 (B*n),f s)=
      energyAppellTensor U ρ (halfSlots (bulkHessian U H B (η/n))) x :=
  harmonic_bulk_input hν hg he hs H B η x

example {t : ℝ} (ht : 0≤ t) {H : J → J → ℂ} (sym : ∀ a b,H a b=H b a) :
    harmonicTransition U t (energyAppellTensor U ρ (complexRaise U⁻¹ (halfSlots H)))=
      energyAppellTensor U ρ (-symSlots (∑ i,rowTensor (fourLabelRows U H t i))) :=
  harmonic_fourth_input hν hg he hs ht sym
end

section
open Finset
open scoped ComplexConjugate
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ}
    (hν : 0< ν) (hg : 0≤ g) (he : 0≤ ε) (hs : 3*ε< ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "J" => SlabCoord (Site n M)
local notation "ρ" => referenceGibbs U
local notation "cH" => hartreeProfile n M hν hg he hs

-- R1 uses B itself in (110), with no extra factor ε.
example (f : Phase n M → ℂ) (x : Phase n M) :
    hartreePerturbation cH f x=
      -∑ i,((x.1 i^3-3*cH i*x.1 i:ℝ):ℂ)*fderiv ℝ f x (momentumDirection i) := by
  rw [hartreePerturbation,←sum_neg_distrib]
  exact sum_congr rfl fun i _ => by push_cast; ring

example {s : ℝ} (h : 0≤ s) (η : ℝ) :
    IsTopWickProjection U (secondCollision U cH (fun x =>
      ∫ t in Ioi 0,portPhase (η/n) t*harmonicTransition U t (fun y => (sigma y.2:ℂ)) x) s)
      (symSlots (labelledSixth U (faceHessian U (η/n)) s)) :=
  face_sixth_projection hν hg he hs h η

example {s : ℝ} (h : 0≤ s) {H : J → J → ℂ} (sym : ∀ a b,H a b=H b a) (B η : ℝ) :
    IsTopWickProjection U (secondCollision U cH (fun x =>
      (n:ℂ)⁻¹*(∫ t in Ioc 0 (B*n),portPhase (η/n) t*
        harmonicTransition U t (fun y => wickTwo H (energyChart U y)) x)) s)
      (symSlots (labelledSixth U (bulkHessian U H B (η/n)) s)) :=
  bulk_sixth_projection hν hg he hs h sym B η

-- Direct normal equations for the sixth part of (110).
example {H : J → J → ℂ} (sym : ∀ a b,H a b=H b a) (T ξ : ℝ) (L : ComplexSlots J 6) :
    let r := fun x =>
      (∫ t in Icc 0 T,portPhase ξ t*hartreePerturbation cH
        (harmonicTransition U t (hartreePerturbation cH (energyAppellTensor U ρ (halfSlots H)))) x)-
      energyAppellTensor U ρ (∫ t in Icc 0 T,portPhase ξ t • symSlots (labelledSixth U H t)) x
    r ∈ phasePolys n M 5 ∧ Integrable (fun x => conj (r x)*energyAppellTensor U ρ L x) ρ ∧
      (∫ x,conj (r x)*energyAppellTensor U ρ L x ∂ρ)=0 := by
  have h := harmonic_D_sixth hν hg he hs T ξ sym
  exact ⟨h.1,(h.2 L).1,(h.2 L).2⟩

example (D : ℕ → ℝ) (ξ : ℝ) {w : ℝ → ℂ}
    (hw : MemLp w 2 (volume.restrict (Icc 0 (D 0)))) (K : ComplexSlots J 2) :
    (∀ x,Integrable (fun t => w t*portPhase ξ t*
      secondCollision U cH (energyAppellTensor U ρ K) t x) (volume.restrict (Icc 0 (D 0)))) ∧
    IsTopWickProjection U
      (weightedSecondCollision U cH (D 0) (fun t => w t*portPhase ξ t) (energyAppellTensor U ρ K))
      (nextLayerX U D (paperWeights D w ξ) K 1) :=
  ⟨(integrated_sixth_projection hν hg he hs (paper_weight_mem ξ hw 0) K).1,
    first_layer_projection hν hg he hs D ξ hw K⟩
end

section
open Finset PacketTopology
open scoped Real ComplexConjugate
variable {n M : ℕ} [NeZero M] {u : Fin (n+1) → ℂ}
local notation "J" => SlabCoord (Site n M)
local notation "Ω" => PacketIndex n M × WaveCircle

-- Counting measure on the three discrete labels, probability Haar on k₁.
example (hu : cMass u=1) (a b : J) :
    (∑ r : Fin (n+1),∑ p : Face M,∑ s : Bool,∫ k,
      slabPacket u ((r,p,s),k) a*conj (slabPacket u ((r,p,s),k) b) ∂waveHaar)=
      if a=b then 1 else 0 := by
  have h := slab_packet_identity hu a b
  have i : Integrable (fun z : Ω => slabPacket u z a*conj (slabPacket u z b)) (packetMeasure n M) :=
    (packet_mem (p:=2) ((packet_continuous u a).mul
    (Complex.continuous_conj.comp (packet_continuous u b)))).integrable (by norm_num)
  unfold packetMeasure at h i
  rw [integral_prod _ i,integral_count,Fintype.sum_prod_type] at h
  simp_rw [Fintype.sum_prod_type (α₁:=Face M) (α₂:=Bool)] at h
  exact h

example (hu : cMass u=1) (z : Ω) : (∑ a,‖slabPacket u z a‖^2)=1 := packet_unit hu z

example (hu : cMass u=1) (A : J → J → ℂ) :
    (∫ z,∑ i,‖∑ j,A i j*slabPacket u z j‖^2 ∂packetMeasure n M)/(((n:ℝ)+1)*M^2)=
      (∑ i,∑ j,‖A i j‖^2)/(((n:ℝ)+1)*M^2) :=
  packet_hs_average hu A

example (hu : cMass u=1) {a : PacketPoint → ℂ} (ha : Continuous a) {G : ℝ} (gp : 0≤ G)
    (h : ∀ p : PacketPoint,p.1 ∈ Icc (0:ℝ) 1 → ‖a p‖≤ G) :
    PairBound (packetHessian (M:=M) u a) G ∧
    (∑ i : J,∑ j,‖packetHessian u a i j‖^2)/(((n:ℝ)+1)*M^2)≤
      2*(∫ k,unitMean (fun X => unitMean (fun y => unitMean (fun z =>
        ‖a (X,k,unitAngle y,unitAngle z)‖^2))) ∂waveHaar) :=
  ⟨packet_hessian_bound hu ha gp h,packet_hessian_hs hu ha⟩

example (u : Fin (n+1) → ℂ) {a b : PacketPoint → ℂ} (ha : Continuous a) (hb : Continuous b)
    (c : ℂ) (i j : J) :
    packetHessian u (fun x => c*a x+b x) i j=c*packetHessian u a i j+packetHessian u b i j ∧
    packetHessian u (fun x => conj (a x)) i j=conj (packetHessian u a i j) ∧
    packetHessian u a i j=packetHessian u a j i :=
  ⟨packet_hessian_linear u ha hb c i j,packet_hessian_conjugate u a i j,packet_odd_symmetric _ i j⟩

variable {ν g ε : ℝ} (hν : 0< ν) (hg : 0≤ g) (he : 0≤ ε) (hs : 3*ε< ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
example (u : Fin (n+1) → ℂ) (a : PacketPoint → ℂ) (x : Phase n M) :
    packetTest U u a (x.1 ∘ mirrorSite,x.2 ∘ mirrorSite)= -packetTest U u a x :=
  packet_test_mirror hν hg he hs u a x

example (u : Fin (n+1) → ℂ) (a : PacketPoint → ℂ) (B η : ℝ) (x : Phase n M) :
    (n:ℂ)⁻¹*(∫ t in Ioc 0 (B*n),portPhase (η/n) t*
      harmonicTransition U t (packetTest U u a) x)=
      energyAppellTensor U (referenceGibbs U)
        (halfSlots (bulkHessian U (packetHessian u a) B (η/n))) x :=
  (packet_bulk_input hν hg he hs u a B η x).2
end

section
open Filter Fin.CommRing PacketTopology
open scoped SchwartzMap Topology Real
variable (g : 𝓢(ℝ, ℂ)) (hg : (∫ x,‖g x‖^2)=1)
variable {b : ∀ n,Fin (n+1)} {X : ℝ} (hx : X ∈ Ioo (0:ℝ) 1)
    (hb : Tendsto (fun n : ℕ => ((b n).val:ℝ)/(n:ℝ)) atTop (𝓝 X))

-- Width and period are different scales. The raw samples carry w^(-1/2).
example (n : ℕ) (x : ℝ) :
    layerSample g n x=g (x/(n:ℝ)^(3/4:ℝ))/(Real.sqrt ((n:ℝ)^(3/4:ℝ)):ℂ) := rfl

example (n : ℕ) (hn : 0< n) (r : Fin (n+1)) :
    HasSum (fun j : ℤ => layerSample g n ((r.val:ℝ)+((n:ℝ)+1)*j)) (wrapped g n r) :=
  (wrapped_summable g hn r).hasSum

example : Tendsto (fun n => Real.sqrt (∑ r,‖wrapped g n r‖^2)) atTop (𝓝 1) :=
  wrapped_length g hg

example : ∀ᶠ n in atTop,∀ M : ℕ,∀ [NeZero M],∀ z : PacketIndex n M × WaveCircle,
    (∑ a,‖slabPacket (wrappedWindow g n) z a‖^2)=1 := by
  filter_upwards [wrapped_unit g hg] with n h
  exact fun _ _ z => packet_unit h z

example {m : ℕ → ℕ} [∀ n,NeZero (m n)] (p : ∀ n,Face (m n)) (s : Bool) (k : ℝ) :
    Tendsto (fun n => cLength (slabPacket (wrappedWindow g n) ((b n,p n,s),(k:WaveCircle))-
      Complex.exp (((b n).val:ℂ)*k*Complex.I) • initialSlabPacket g (b n) (p n) s k))
      atTop (𝓝 0) := by
  simpa only [normal_carrier] using frame_initial_limit g hg hx hb p s k

example (h : ℤ) (k : ℕ → WaveCircle) :
    Tendsto (fun n => cLength (fun r : Fin (n+1) =>
      normalPacket (wrappedWindow g n) (b n) (k n) (r+h)-
      fourier h (k n)*normalPacket (wrappedWindow g n) (b n) (k n) r))
      atTop (𝓝 0) :=
  normal_translation g hg hx hb h k

-- The actual R6 window discharges the normalization premise of the R21 bound.
example {ν B A H L G : ℝ} (hν : 0< ν) (hp : 0< B) (ha : 0≤ A) (lp : 0≤ L)
    (gp : 0≤ G) (hh : 1≤ H) :
    ∃ C : ℝ,0≤ C ∧ ∃ e : ℕ → ℝ,Tendsto e atTop (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop,
      densityCut n≤ B*n ∧ ∀ M : ℕ,∀ [NeZero M],∀ x : InputBoard ν A H n M,∀ c : InputClock B L,
        ∀ a : PacketPoint → ℂ,Continuous a →
          (∀ p : PacketPoint,p.1 ∈ Icc (0:ℝ) 1 → ‖a p‖≤ G) →
          TimeDensityBounds B n C (e n)
            (labelledDensity hν x c (bulkHessian
              (hartreeEnergyRoot n M hν (by norm_num : (0:ℝ)≤1) x.he x.hs)
              (packetHessian (wrappedWindow g n) a) B)) := by
  obtain ⟨C,cp,e,z,t⟩ := packet_density_bounds hν hp ha lp gp hh
  refine ⟨C,cp,e,z,?_⟩
  filter_upwards [t,wrapped_unit g hg] with n a u
  exact ⟨a.1,fun M _ x c => a.2 M x c _ u⟩
end

section
open Filter Finset Fin.CommRing PacketTopology
open scoped SchwartzMap Topology Real ComplexConjugate
variable {n M : ℕ} [NeZero M] {ι : Type*} [Fintype ι]
local notation "J" => SlabCoord (Site n M)

-- Position is evaluated on the output row. All three lattice shifts are positive.
example (i j : Bool) (d h l r : ℤ) (c : ℂ) (v : J → ℂ) (a : J) :
    let t : SlabMode := ⟨i,j,h,l,r,fun x => c*fourier d (unitAngle x),by fun_prop⟩
    (∑ b,modeMatrix t a b*v b)=if packetMomentum a=i then
      c*fourier d (unitAngle (((packetSite a).1.val:ℝ)/((n:ℝ)+1)))*
      v (energyIndex j (packetSite a+((h:Fin (n+1)),(l:ZMod M),(r:ZMod M)))) else 0 := by
  intro t
  exact mode_matrix_action t v a

example (p a : Face M) (h l : ℤ) :
    transverseWave p (a+((h:ZMod M),(l:ZMod M)))=
      (fourier h (unitAngle ((p.1.val:ℝ)/M))*fourier l (unitAngle ((p.2.val:ℝ)/M)))*
        transverseWave p a :=
  transverse_translation p a h l

example (P : ι → SlabMode) :
    ∃ C : ℝ,0≤ C ∧ ∀ n M : ℕ,∀ [NeZero M],∀ v : SlabCoord (Site n M) → ℂ,
      cLength (fun i => ∑ j,slabQuantize P i j*v j)≤ C*cLength v :=
  slab_quantize_bound P

variable (g : 𝓢(ℝ, ℂ)) {b : ∀ n,Fin (n+1)} {X : ℝ}
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)] {p : ∀ n,Face (m n)} {y z : WaveCircle}
variable (hg : (∫ x,‖g x‖^2)=1) (hx : X ∈ Ioo (0:ℝ) 1)
    (hb : Tendsto (fun n : ℕ => ((b n).val:ℝ)/(n:ℝ)) atTop (𝓝 X))
    (hy : Tendsto (fun n => gridAngle (p n).1) atTop (𝓝 y))
    (hz : Tendsto (fun n => gridAngle (p n).2) atTop (𝓝 z))

example (s : Bool) (k : WaveCircle) (P : ι → SlabMode) :
    Tendsto (fun n => cLength (fun a =>
      (∑ j,slabQuantize P a j*slabPacket (wrappedWindow g n) ((b n,p n,s),k) j)-
      normalPacket (wrappedWindow g n) (b n) k (packetSite a).1*
      transverseWave (p n) (packetSite a).2*
      (∑ j,slabSymbol P (X,k,y,z) (packetMomentum a) j*energyPolar s j)))
      atTop (𝓝 0) :=
  polynomial_packet_limit g hg hx hb hy hz s k P

example (k : WaveCircle) (P : ι → SlabMode) :
    Tendsto (fun n => ∑ s,cMass (fun a =>
      packetRow (wrappedWindow g n) (slabQuantize P a) ((b n,p n,s),k)))
      atTop (𝓝 (∑ i,∑ j,‖slabSymbol P (X,k,y,z) i j‖^2)) :=
  polynomial_packet_mass_limit g hg hx hb hy hz k P

-- Use the actual two-face energy Hessian of (44) and the unwrapped
-- initial vector in (50). The latter propagation limit is still an input.
variable {ν A H : ℝ} (hν : 0< ν) (x : ∀ n,InputBoard ν A H n (m n)) (ξ : ℕ → ℝ)
local notation "F" => (fun t : ℕ => faceHessian
  (hartreeEnergyRoot t (m t) hν (by norm_num : (0:ℝ)≤1) (InputBoard.he (x t)) (InputBoard.hs (x t))) (ξ t))

example (k : ℝ) (P : ι → SlabMode) (f : Bool → ℂ)
    (h50 : ∀ s,Tendsto (fun n => cLength (fun i =>
      (∑ j,F n i j*initialSlabPacket g (b n) (p n) s k j)-
      f s*initialSlabPacket g (b n) (p n) s k i)) atTop (𝓝 0)) :
    Tendsto (fun n => ∑ s,cMass (fun a => packetRow (wrappedWindow g n)
      (fun j => F n a j-slabQuantize P a j) ((b n,p n,s),(k:WaveCircle))))
      atTop (𝓝 (∑ i,∑ j,‖(∑ s,f s*energyPolar s i*conj (energyPolar s j))-
        slabSymbol P (X,(k:WaveCircle),y,z) i j‖^2)) := by
  apply face_polynomial_error_limit g hg hx hb hy hz k P f (A:=F) _ h50
  exact Eventually.of_forall fun n =>
    face_hessian_bound hν (by norm_num : (0:ℝ)≤1) (x n).he (x n).hs (ξ n)

example (P : ι → SlabMode) :
    ∃ C : ℝ,∀ᶠ n in atTop,∀ b : Fin (n+1),∀ p : Face (m n),∀ k : WaveCircle,
      (∑ s,cMass (fun a => packetRow (wrappedWindow g n)
        (fun j => F n a j-slabQuantize P a j) ((b,p,s),k)))≤ C := by
  obtain ⟨C,h⟩ := face_polynomial_domination P
  refine ⟨C,?_⟩
  filter_upwards [wrapped_unit g hg] with n hn
  exact h n (m n) _ hn _ (face_hessian_bound hν (by norm_num : (0:ℝ)≤1) (x n).he (x n).hs (ξ n))
end

section
open Filter Finset PacketTopology
open scoped SchwartzMap Topology Real ComplexConjugate
variable {n M : ℕ} [NeZero M] {ι : Type*} [Fintype ι]
local notation "J" => SlabCoord (Site n M)

example (b : Fin (n+1)) (p : Face M) :
    frameLaw.real {q | frameAddress n M q=(b,p)}=1/(((n:ℝ)+1)*M^2) :=
  frame_address_volume (b,p)

example {u : Fin (n+1) → ℂ} (hu : cMass u=1) (A : J → J → ℂ) :
    (∫ q,∑ s,∑ i,‖∑ j,A i j*slabPacket u (frameLabel n M q s) j‖^2 ∂frameLaw)=
      (∑ i,∑ j,‖A i j‖^2)/(((n:ℝ)+1)*M^2) :=
  frame_mass_integral hu A

example : ∀ᵐ q ∂frameLaw,q.2.1 ∈ Ioo (0:ℝ) 1 ∧
    ∃ k : ℝ,(k:WaveCircle)=q.1 ∧ Real.sin k≠0 := by
  filter_upwards [frame_interior,frame_nongrazing] with q h t
  exact ⟨h.1,t⟩

variable (g : 𝓢(ℝ, ℂ)) (hg : (∫ x,‖g x‖^2)=1)
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)] (hm : Tendsto m atTop atTop)

example (P : ι → SlabMode) :
    Tendsto (fun n : ℕ => (∑ i,∑ j,‖slabQuantize (n:=n) (M:=m n) P i j‖^2)/
      (((n:ℝ)+1)*(m n:ℝ)^2)) atTop
      (𝓝 (∫ k,unitMean (fun x => unitMean (fun y => unitMean (fun z =>
        ∑ i,∑ j,‖slabSymbol P (x,k,unitAngle y,unitAngle z) i j‖^2))) ∂waveHaar)) := by
  obtain ⟨i,t⟩ := polynomial_hs_limit g hg hm P
  unfold matrixSymbolEnergy at t
  rw [frame_iterated_integral i] at t
  exact t

example (T : ι → ScalarMode) (x : ℝ) (k y z : WaveCircle) (i j : Bool) :
    slabSymbol (branchPolynomial T) (x,k,y,z) i j=
      ∑ s,(if s then scalarPolynomial T (x,k,y,z) else scalarPolynomial T (x,-k,-y,-z))*
        energyPolar s i*conj (energyPolar s j) := by
  rw [branch_polynomial_symbol]
  rfl

-- Before projections, both the complex pairing and the comparison
-- matrix's squared norm approach the same two-branch energy.
example (T : ι → ScalarMode) :
    let B := fun n : ℕ => slabQuantize (n:=n) (M:=m n) (branchPolynomial T)
    let Q := fun n : ℕ => packetMatrix (wrappedWindow g n) (packetSample (M:=m n) (scalarPolynomial T))
    Tendsto (fun n : ℕ => (∑ i,∑ j,‖B n i j‖^2)/(((n:ℝ)+1)*(m n:ℝ)^2))
      atTop (𝓝 (2*symbolEnergy (scalarPolynomial T))) ∧
    Tendsto (fun n : ℕ => (1/(((n:ℝ)+1)*(m n:ℝ)^2)) • (∑ i,∑ j,conj (B n i j)*Q n i j))
      atTop (𝓝 ((2*symbolEnergy (scalarPolynomial T):ℝ):ℂ)) ∧
    Tendsto (fun n : ℕ => (∑ i,∑ j,‖Q n i j-B n i j‖^2)/(((n:ℝ)+1)*(m n:ℝ)^2))
      atTop (𝓝 0) :=
  unprojected_polynomial_limit g hg hm T

-- R6 (44) supplies the half bound for the real slab. Keep (50) and
-- the L² approximation as explicit inputs and take the size limit first.
variable {ν A H : ℝ} (hν : 0< ν) (x : ∀ n,InputBoard ν A H n (m n)) (ξ : ℕ → ℝ)
local notation "F" => (fun t : ℕ => faceHessian
  (hartreeEnergyRoot t (m t) hν (by norm_num : (0:ℝ)≤1) (InputBoard.he (x t)) (InputBoard.hs (x t))) (ξ t))

example (f : PacketPoint → Bool → ℂ) (h50 : FacePacketPropagation g F f)
    (P : ι → SlabMode) :
    Tendsto (fun n : ℕ => (∑ i,∑ j,‖F n i j-slabQuantize P i j‖^2)/(((n:ℝ)+1)*(m n:ℝ)^2))
      atTop (𝓝 (∫ q,∑ i,∑ j,‖polarSymbol (f (framePoint q)) i j-
        slabSymbol P (framePoint q) i j‖^2 ∂frameLaw)) :=
  (face_polynomial_hs_limit g hg hm (Eventually.of_forall fun n : ℕ =>
    face_hessian_bound hν (by norm_num : (0:ℝ)≤1) (x n).he (x n).hs (ξ n)) h50 P).2

example (f : PacketPoint → Bool → ℂ) (h50 : FacePacketPropagation g F f)
    {I : ℕ → Type*} [∀ j,Fintype (I j)] (P : ∀ j,I j → SlabMode)
    (hP : Tendsto (fun j => matrixSymbolEnergy (faceSymbolDifference f (P j))) atTop (𝓝 0)) :
    Tendsto (fun j => limsup (fun n : ℕ =>
      (Real.sqrt (((n:ℝ)+1)*(m n:ℝ)^2))⁻¹*
        Real.sqrt (∑ a,∑ b,‖F n a b-slabQuantize (P j) a b‖^2)) atTop) atTop (𝓝 0) :=
  face_hs_approximation g hg hm (Eventually.of_forall fun n : ℕ =>
    face_hessian_bound hν (by norm_num : (0:ℝ)≤1) (x n).he (x n).hs (ξ n)) h50 P hP
end

section
open Filter Finset PacketTopology
open scoped SchwartzMap Topology Real ComplexConjugate
variable {n M : ℕ} [NeZero M] {ι : Type*} [Fintype ι]
local notation "J" => SlabCoord (Site n M)

-- A cyclic offset and the extra grid step in a reflected output row.
example (t : ScalarMode) (s i j : Bool) (r l : J) :
    let P := polarMode t s i j
    modeMatrix P l r=rowPhase t.position (-P.normal) n*modeMatrix (transposeMode P) r l ∧
    (-modeMatrix P (packetMirror r) (packetMirror l))=
      rowPhase t.position (-1) n*modeMatrix (oddMirrorMode P) r l :=
  ⟨polar_mode_transpose t s i j r l,polar_mode_mirror t s i j r l⟩

example (p h : ℤ) : Tendsto (rowPhase p h) atTop (𝓝 1) := row_phase_limit p h

example (f : C(PacketPoint,ℂ)) :
    ‖symbolClass f‖^2=(∫ k,unitMean (fun x => unitMean (fun y => unitMean (fun z =>
      ‖f (x,k,unitAngle y,unitAngle z)‖^2))) ∂waveHaar) :=
  symbol_class_energy f

variable {u : Fin (n+1) → ℂ} (hu : cMass u=1)

example (a b : SymbolSpace) :
    (∑ i : J,∑ j,‖packetHessianL2 u a i j-packetHessianL2 u b i j‖^2)/
      (((n:ℝ)+1)*M^2)≤2*‖a-b‖^2 :=
  packet_L2_difference hu a b

example (a : SymbolSpace) (i j : J) :
    packetHessianL2 u (star a) i j=conj (packetHessianL2 u a i j) :=
  packet_L2_conjugate hu a i j

-- Check the Wick observable itself, including the scalar odd projection.
example (V : Matrix (Site n M) (Site n M) ℝ) (a : C(PacketPoint,ℂ)) (y : Phase n M) :
    wickTwo (packetHessianL2 u (symbolClass a)) (energyChart V y)=
      packetTest V u (fun x => (a x-a (1-x.1,-x.2.1,x.2.2))/2) y := by
  rw [packet_L2_continuous_input hu]
  rfl

variable (g : 𝓢(ℝ, ℂ)) (hg : (∫ x,‖g x‖^2)=1)
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)] (hm : Tendsto m atTop atTop)

-- Both matrix projections are inside the norm.
example (T : ι → ScalarMode) (h : MirrorOddSymbol (scalarPolynomial T)) :
    Tendsto (fun n : ℕ => (∑ i,∑ j,‖packetOdd
      (packetMatrix (wrappedWindow g n) (packetSample (M:=m n) (scalarPolynomial T))) i j-
        slabQuantize (branchPolynomial T) i j‖^2)/(((n:ℝ)+1)*(m n:ℝ)^2)) atTop (𝓝 0) :=
  projected_polynomial_limit g hg hm T h

example (T : ScalarPolynomialData) :
    ∀ᵐ q ∂frameLaw,∀ i j,
      slabSymbol (branchPolynomial (oddPolynomial T.terms)) (framePoint q) i j=
        ∑ s,(if s then comparisonClass T q else reverseClass (comparisonClass T) q)*
          energyPolar s i*conj (energyPolar s j) :=
  comparison_branches T

-- R12 before (106), with no polynomial approximation premise.
example (a : SymbolSpace) :
    ∃ T : ℕ → ScalarPolynomialData,
      Tendsto (fun j => comparisonClass (T j)) atTop (𝓝 ((1/2:ℂ) • (a-mirrorClass a))) ∧
      Tendsto (fun j => reverseClass (comparisonClass (T j))) atTop
        (𝓝 (reverseClass ((1/2:ℂ) • (a-mirrorClass a)))) ∧
      Tendsto (fun j => limsup (fun n : ℕ =>
        (Real.sqrt (((n:ℝ)+1)*(m n:ℝ)^2))⁻¹*
          Real.sqrt (∑ r,∑ l,‖packetHessianL2 (M:=m n) (wrappedWindow g n) a r l-
            oddTranslation (T j) r l‖^2)) atTop) atTop (𝓝 0) := by
  obtain ⟨T,_,p,r,h⟩ := projected_symbol_limit g hg hm a
  refine ⟨T,p,r,?_⟩
  simp only [hs_distance_formula,cLength,hs_entries_mass] at h
  exact h

variable {ν A H : ℝ} (hν : 0< ν) (x : ∀ n,InputBoard ν A H n (m n))
local notation "U" => (fun n => hartreeEnergyRoot n (m n) hν
  (by norm_num : (0:ℝ)≤1) (InputBoard.he (x n)) (InputBoard.hs (x n)))

-- The same translations work inside S(na)* H S(na) and the (111) integral.
example (f : C(PacketPoint,ℂ))
    (hf : ∀ y : PacketPoint,y.1 ∈ Set.Icc (0:ℝ) 1 → f (1-y.1,-y.2.1,y.2.2)= -f y) :
    ∃ T : ℕ → ScalarPolynomialData,
      Tendsto (fun j => comparisonClass (T j)) atTop (𝓝 (symbolClass f)) ∧
      Tendsto (fun j => reverseClass (comparisonClass (T j))) atTop
        (𝓝 (reverseClass (symbolClass f))) ∧
      (∀ a : ℝ,0≤ a → Tendsto (fun j => limsup (fun n : ℕ =>
        hsDistance (transportedHessian (U n) (packetHessian (wrappedWindow g n) f) (n*a))
          (transportedHessian (U n) (oddTranslation (T j)) (n*a))) atTop) atTop (𝓝 0)) ∧
      (∀ B : ℝ,0≤ B → ∀ η : ℝ,Tendsto (fun j => limsup (fun n : ℕ =>
        hsDistance (bulkHessian (U n) (packetHessian (wrappedWindow g n) f) B (η/n))
          (bulkHessian (U n) (oddTranslation (T j)) B (η/n))) atTop) atTop (𝓝 0)) :=
  physical_packet_replacement g hg hm hν x f hf
end

section
open Filter SlabHeat3D.PacketTopology
open scoped SchwartzMap FourierTransform Topology Real
variable {n M : ℕ} [NeZero M] {ν ε : ℝ} (hν : 0< ν) (he : 0≤ ε) (hs : 3*ε< ν^4)
    (p : Face M) (s : Bool) (k b : ℝ) (g : 𝓢(ℝ,ℂ))
    (hg : HasCompactSupport (fun u : ℝ => (𝓕 g) u))
local notation "W" => (slabFlight (n:=n) hν he hs p s k b g)
local notation "hu" => (by norm_num : (0:ℝ)≤1)

-- Restore the angular measure and each successive wall factor in (46).
example (hn : 0< n) (j : ℕ) (t r : ℝ) :
    flightPacket W j 0 t r=∫ h,angularFlight W j t r h :=
  flight_packet_angular hn W j t r

include hg in
example (J : ℕ) (t : ℝ) (i : Site n M) :
    HasDerivAt (fun a => siteFlight W p J 0 a i) (siteFlight W p J 1 t i) t ∧
    HasDerivAt (fun a => siteFlight W p J 1 a i) (siteFlight W p J 2 t i) t :=
  ⟨site_flight_deriv hν he hs p s k b g hg J 0 t i,
    site_flight_deriv hν he hs p s k b g hg J 1 t i⟩

-- Test the original equation with actual friction, full potential and 1/M wave.
include hg in
example (J : ℕ) (t : ℝ) (i : Site n M) :
    siteFlight W p J 2 t i+(friction i:ℂ)*siteFlight W p J 1 t i+
      (complexStiffness (physicalHartree n M hν hu he hs) *ᵥ siteFlight W p J 0 t) i=
    ((3*ε*(hartreeProfile n M hν hu he hs i-periodicHartreeValue hν hu he n M hs):ℝ):ℂ)*
      siteFlight W p J 0 t i+
    ((if i.1=0 then unpairedGhost W J t false else 0)+
      (if i.1=Fin.last n then unpairedGhost W J t true else 0))*
        (faceCharacter p (-i.2)/(M:ℂ)) := by
  have e := physical_flight_equation hν he hs p s k b g hg J t i
  rw [openLayerContrast,layerContrast,dif_pos (Nat.le_of_lt_succ i.1.isLt)] at e
  have a : hartreeProfile n M hν hu he hs i=hartreeProfile n M hν hu he hs (i.1,0) :=
    physical_hartree_constant_on_layer hν hu he hs i.1 i.2 0
  rw [a]
  exact e

example {m : ℕ → ℕ} [∀ i,NeZero (m i)] {e : ℕ → ℝ}
    (ha : ∀ i,0≤ e i) (hc : ∀ i,3*e i< ν^4) (hz : Tendsto e atTop (𝓝 0))
    {q : ∀ i,Face (m i)} {y z : WaveCircle}
    (hy : Tendsto (fun i => gridAngle (q i).1) atTop (𝓝 y))
    (hw : Tendsto (fun i => gridAngle (q i).2) atTop (𝓝 z)) (hk : Real.sin k≠0) :
    Tendsto (fun i => ‖wallAmplitude (slabBulkMass hν (ha i) (hc i) i (m i) (q i))
      s (firstWall s k) k‖^2) atTop (𝓝 (wallReflectivity (limitingNormalMass ν y z) k)) := by
  simpa only [pow_one] using (physical_reflection_limit hν ha hc hz hy hw s hk 1).2
end

section
open Filter SlabHeat3D.PacketTopology
open scoped SchwartzMap FourierTransform Topology Real
variable {ν E T : ℝ} (hν : 0< ν) (hT : 0≤ T) (g : 𝓢(ℝ,ℂ))
    (hg : HasCompactSupport (fun u : ℝ => (𝓕 g) u)) (s : Bool) (k : ℝ)
include hg

-- R6 (47) with the transverse norm restored, also at neighbouring rows.
example {H : ℝ} (hH : 0≤ H) (j l m : ℕ) :
    ∃ C : ℝ,0≤ C ∧ ∀ᶠ n : ℕ in atTop,∀ (M : ℕ) [NeZero M] (ε : ℝ)
      (he : 0≤ ε) (_ : ε≤ E) (hs : 3*ε< ν^4) (p : Face M) (b : ℝ),
      let P := slabFlight (n:=n) hν he hs p s k b g
      ∀ t ∈ Set.Icc 0 (T*n),∀ r h : ℝ,|h|≤ H →
        cLength (fun x => flightPacket P j l t (r+h)*transverseWave p x)≤
        C/Real.sqrt (packetWidth n)/
          (1+|r-(imageCenter n P.wall b j+(-1:ℝ)^j*flightSpeed P.d s k*t)|/packetWidth n)^m := by
  simpa only [transverse_row_length,flightCenter] using
    physical_flight_envelope (E:=E) g hg s k hν hT hH j l m

-- (48) integrates the site norm of the uncut potential times one image.
example (hE : 3*E< ν^4) (hk : Real.sin k≠0) (j : ℕ) :
    ∃ C : ℝ,0≤ C ∧ ∀ᶠ n : ℕ in atTop,∀ (M : ℕ) [NeZero M] (ε : ℝ)
      (he : 0≤ ε) (_ : ε≤ E) (hs : 3*ε< ν^4) (p : Face M) (b : ℝ),
      let P := slabFlight (n:=n) hν he hs p s k b g
      (∫ t in Set.Icc 0 (T*n),cLength (fun i : Site n M =>
        openLayerContrast hν he hs n M i.1.val*flightPacket P j 0 t i.1.val*
          transverseWave p i.2))≤ C*ε*Real.sqrt (packetWidth n) := by
  obtain ⟨C,hC,a⟩ := physical_layer_integral hν hE hT g hg s hk j
  refine ⟨C,hC,?_⟩
  filter_upwards [a] with n hn
  exact fun M _ ε he hb hs p b => (hn M ε he hb hs p b).2

-- Test the complete residual using actual time derivatives on the slab.
example {ℓ X : ℝ} {m : ℕ → ℕ} [∀ n,NeZero (m n)] {ε : ℕ → ℝ}
    (he : ∀ n,0≤ ε n) (hs : ∀ n,3*ε n< ν^4)
    (h : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (p : ∀ n,Face (m n)) {y z : WaveCircle}
    (hy : Tendsto (fun n => gridAngle (p n).1) atTop (𝓝 y))
    (hz : Tendsto (fun n => gridAngle (p n).2) atTop (𝓝 z))
    {b : ℕ → ℝ} (hx : X ∈ Set.Ioo (0:ℝ) 1) (hb : Tendsto (fun n => b n/n) atTop (𝓝 X))
    (hk : Real.sin k≠0) (J : ℕ)
    (stop : normalTravel (limitingNormalMass ν y z) k*T< firstSpan (firstWall s k) X+J) :
    Tendsto (fun n : ℕ =>
      let P := slabFlight (n:=n) hν (he n) (hs n) (p n) s k (b n) g
      let K := physicalHartree n (m n) hν (by norm_num : (0:ℝ)≤1) (he n) (hs n)
      let q := siteFlight P (p n) J 0
      ∫ t in Set.Icc 0 (T*n),cLength (fun i =>
        deriv (deriv (fun a => q a i)) t+(friction i:ℂ)*deriv (fun a => q a i) t+
          (complexStiffness K *ᵥ q t) i)) atTop (𝓝 0) := by
  apply (physical_forcing_limit hν hT he hs h p hy hz hx hb g hg s hk J stop).congr
  intro n
  let P := slabFlight (n:=n) hν (he n) (hs n) (p n) s k (b n) g
  have d (i : Site n (m n)) (l : ℕ) :
      deriv (fun a => siteFlight P (p n) J l a i)=fun t => siteFlight P (p n) J (l+1) t i :=
    funext fun t => (site_flight_deriv hν (he n) (hs n) (p n) s k (b n) g hg J l t i).deriv
  dsimp only
  apply integral_congr_ae
  filter_upwards with t
  congr 1
  funext i
  rw [d i 0,d i (0+1)]
  rfl
end

section
open Filter SlabHeat3D.PacketTopology
open scoped SchwartzMap FourierTransform Topology Real
variable {ν ℓ X T : ℝ} (hν : 0< ν) {m : ℕ → ℕ} [∀ n,NeZero (m n)]
    {ε : ℕ → ℝ} (he : ∀ n,0≤ ε n) (hs : ∀ n,3*ε n< ν^4)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (p : ∀ n,Face (m n)) {y z : WaveCircle}
    (hy : Tendsto (fun n => gridAngle (p n).1) atTop (𝓝 y))
    (hz : Tendsto (fun n => gridAngle (p n).2) atTop (𝓝 z))
    (g : 𝓢(ℝ,ℂ)) (hg : HasCompactSupport (fun u : ℝ => (𝓕 g) u))
    (s : Bool) (k : ℝ)
local notation "unitSpring" => (by norm_num : (0:ℝ)≤1)
local notation "U" => (fun n => hartreeEnergyRoot n (m n) hν unitSpring (he n) (hs n))
local notation "D" => limitingNormalMass ν y z
include scale hy hz hg

-- R6 after (47). Test the full slab, with the actual root, parity of the
-- envelope, transverse wave, complex wall amplitude and moving carrier.
example {b t : ℕ → ℝ} (hb : Tendsto (fun n => b n/n) atTop (𝓝 X))
    (ht : Tendsto (fun n => t n/n) atTop (𝓝 T)) (hf : ∀ᶠ n in atTop,0≤ t n)
    {j J : ℕ} (hj : j≤ J)
    (gap : firstSpan (firstWall s k) X+j-normalTravel D k*T ∈ Set.Ioo (0:ℝ) 1) :
    Tendsto (fun n =>
      let P := slabFlight (n:=n) hν (he n) (hs n) (p n) s k (b n) g
      let x := imageCenter n (firstWall s k) (b n) j
      let c := x+(-1:ℝ)^j*flightSpeed P.d s k*t n
      let v := fun r : Fin (n+1) =>
        (flightChar ((-1)^j*k*(r.val-x))*Complex.exp (flightRate P.d s k*t n))*
          g ((-1:ℝ)^j*(r.val-c)/packetWidth n)/(Real.sqrt (packetWidth n):ℂ)
      cLength (Sum.elim (complexStiffness (U n) *ᵥ siteFlight P (p n) J 0 (t n))
        (siteFlight P (p n) J 1 (t n))-
        wallAmplitude P.d s (firstWall s k) k^j • polarLift (p n) s v)) atTop (𝓝 0) :=
  physical_reflected_image hν he hs scale p hy hz g hg s k hb ht hf hj gap

-- At time zero recover the original R6 energy input and the phase of
-- the actual wrapped frame used by R13.
example (hx : X ∈ Set.Ioo (0:ℝ) 1) {b : ∀ n,Fin (n+1)}
    (hb : Tendsto (fun n : ℕ => ((b n).val:ℝ)/n) atTop (𝓝 X)) (J : ℕ) :
    Tendsto (fun n => cLength (flightEnergy (U n)
      (slabFlight hν (he n) (hs n) (p n) s k (b n).val g) (p n) J 0-
      initialSlabPacket g (b n) (p n) s k)) atTop (𝓝 0) := by
  have v := physical_initial_image hν he hs scale p hy hz g hg s k hx
    (b:=fun n => (b n).val) hb J
  simp only [Complex.ofReal_natCast] at v
  exact v

example (hn : (∫ x,‖g x‖^2)=1) (hx : X ∈ Set.Ioo (0:ℝ) 1) {b : ∀ n,Fin (n+1)}
    (hb : Tendsto (fun n : ℕ => ((b n).val:ℝ)/n) atTop (𝓝 X)) (J : ℕ) :
    Tendsto (fun n => cLength (slabPacket (wrappedWindow g n) ((b n,p n,s),(k:WaveCircle))-
      fourier ((b n).val:ℤ) (k:WaveCircle) •
        flightEnergy (U n) (slabFlight hν (he n) (hs n) (p n) s k (b n).val g) (p n) J 0))
      atTop (𝓝 0) :=
  frame_image_initial hν he hs scale p hy hz g hg s k hn hx hb J
end

section
open Filter SlabHeat3D.PacketTopology
open scoped SchwartzMap FourierTransform Topology Real

-- Identify S on both real components using the actual state flow,
-- with the transpose in the coefficient kernel accounted for.
example {n M : ℕ} [NeZero M] (U : Matrix (Site n M) (Site n M) ℝ)
    (v : SlabCoord (Site n M) → ℂ) (t : ℝ) (i : SlabCoord (Site n M)) :
    (slabEvolution U t v i).re=oneStateFlow U t (fun a => (v a).re) i ∧
    (slabEvolution U t v i).im=oneStateFlow U t (fun a => (v a).im) i := by
  constructor
  · have e := congrArg Complex.re (slab_evolution_real U t (fun a => (v a).re) i)
    simpa [slabEvolution,Complex.re_sum,Complex.mul_re] using e
  · have e := congrArg Complex.re (slab_evolution_real U t (fun a => (v a).im) i)
    simpa [slabEvolution,Complex.re_sum,Complex.im_sum,Complex.mul_re,Complex.mul_im] using e

open PacketTopology
variable {ν ℓ X T : ℝ} (hν : 0< ν) {m : ℕ → ℕ} [∀ n,NeZero (m n)]
    {ε : ℕ → ℝ} (he : ∀ n,0≤ ε n) (hs : ∀ n,3*ε n< ν^4)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (p : ∀ n,Face (m n)) {y z : WaveCircle}
    (hy : Tendsto (fun n => gridAngle (p n).1) atTop (𝓝 y))
    (hz : Tendsto (fun n => gridAngle (p n).2) atTop (𝓝 z))
    (g : 𝓢(ℝ,ℂ)) (hg : HasCompactSupport (fun u : ℝ => (𝓕 g) u))
    (s : Bool) {k : ℝ} (hk : Real.sin k≠0)
    {b : ℕ → ℝ} (hx : X ∈ Set.Ioo (0:ℝ) 1) (hb : Tendsto (fun n => b n/n) atTop (𝓝 X))
local notation "unitSpring" => (by norm_num : (0:ℝ)≤1)
local notation "U" => (fun n => hartreeEnergyRoot n (m n) hν unitSpring (he n) (hs n))
local notation "D" => limitingNormalMass ν y z
local notation "P" => (fun n => slabFlight (n:=n) hν (he n) (hs n) (p n) s k (b n) g)
include scale hy hz hg hk hx hb

-- R6 after (48). Check the full closed time window in energy and the
-- actual time derivative at every bath port against the output in (44).
example (hT : 0≤ T) (J : ℕ)
    (stop : normalTravel D k*T< firstSpan (firstWall s k) X+J) :
    Tendsto (fun n : ℕ => sSup ((fun t => cLength
      (slabEvolution (U n) t (flightInput (P n) (p n))-
        Sum.elim (complexStiffness (U n) *ᵥ siteFlight (P n) (p n) J 0 t)
          (siteFlight (P n) (p n) J 1 t))) '' Set.Icc 0 (T*n))) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => Real.sqrt (∫ t in Set.Icc 0 (T*n),
      ∑ o : BathPort (m n),‖complexTrace (fullFaceTrace (U n)) (flightInput (P n) (p n)) t o-
        deriv (fun a => siteFlight (P n) (p n) J 0 a (heatSite o)) t‖^2)) atTop (𝓝 0) := by
  have h := physical_propagation_limit hν he hs scale p hy hz g hg s hk hx hb hT J stop
  refine ⟨h.1,h.2.congr fun n => ?_⟩
  have d (o : BathPort (m n)) (t : ℝ) :
      deriv (fun a => siteFlight (P n) (p n) J 0 a (heatSite o)) t=
      siteFlight (P n) (p n) J 1 t (heatSite o) :=
    (site_flight_deriv hν (he n) (hs n) (p n) s k (b n) g hg J 0 t (heatSite o)).deriv
  simp_rw [d,c_length_sq]
  rfl

-- The first step of (49) uses the entire complex reflected amplitude.
example {t : ℕ → ℝ} (ht : Tendsto (fun n => t n/n) atTop (𝓝 T))
    (hf : ∀ᶠ n in atTop,0≤ t n) (j : ℕ)
    (gap : firstSpan (firstWall s k) X+j-normalTravel D k*T ∈ Set.Ioo (0:ℝ) 1) :
    Tendsto (fun n => cLength (slabEvolution (U n) (t n)
      (polarLift (p n) s (fun r : Fin (n+1) => openPacket g n (b n) r*
        Complex.exp (((r.val:ℂ)-b n)*k*Complex.I)))-
      wallAmplitude (P n).d s (firstWall s k) k^j •
        polarLift (p n) s (fun r : Fin (n+1) => reflectedProfile (P n) j (t n) r.val)))
      atTop (𝓝 0) :=
  physical_forward_image hν he hs scale p hy hz g hg s hk hx hb ht hf j gap
end

section
open Filter SlabHeat3D.PacketTopology
open scoped SchwartzMap FourierTransform Topology Real ComplexConjugate

-- Check the adjoint convention against the ordinary complex energy pairing.
example {n M : ℕ} [NeZero M] (U : Matrix (Site n M) (Site n M) ℝ)
    (t : ℝ) (x y : SlabCoord (Site n M) → ℂ) :
    (∑ i,conj (x i)*slabAdjoint U t y i)=∑ i,conj (slabEvolution U t x i)*y i :=
  slab_adjoint_pair U t x y

open PacketTopology
variable {ν ℓ X T : ℝ} (hν : 0< ν) {m : ℕ → ℕ} [∀ n,NeZero (m n)]
    {ε : ℕ → ℝ} (he : ∀ n,0≤ ε n) (hs : ∀ n,3*ε n< ν^4)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (p : ∀ n,Face (m n)) {y z : WaveCircle}
    (hy : Tendsto (fun n => gridAngle (p n).1) atTop (𝓝 y))
    (hz : Tendsto (fun n => gridAngle (p n).2) atTop (𝓝 z))
    (g : 𝓢(ℝ,ℂ)) (hg : HasCompactSupport (fun u : ℝ => (𝓕 g) u))
    (s : Bool) {k : ℝ} (hk : Real.sin k≠0)
    {b : ℕ → ℝ} (hx : X ∈ Set.Ioo (0:ℝ) 1) (hb : Tendsto (fun n => b n/n) atTop (𝓝 X))
local notation "unitSpring" => (by norm_num : (0:ℝ)≤1)
local notation "U" => (fun n => hartreeEnergyRoot n (m n) hν unitSpring (he n) (hs n))
local notation "D" => limitingNormalMass ν y z
local notation "P" => (fun n => slabFlight (n:=n) hν (he n) (hs n) (p n) s k (b n) g)
include scale hy hz hg hk hx hb
variable {t : ℕ → ℝ} (ht : Tendsto (fun n => t n/n) atTop (𝓝 T))
    (hf : ∀ᶠ n in atTop,0≤ t n) (j : ℕ)
    (gap : firstSpan (firstWall s k) X+j-normalTravel (limitingNormalMass ν y z) k*T ∈ Set.Ioo (0:ℝ) 1)
    (hn : (∫ x,‖g x‖^2)=1)
include ht hf gap hn

-- R6 (49) and the surviving energy used in (50). Write the input at
-- its real centre and apply the transpose of the real propagation kernel
-- to S(t)v. The coefficient is the j-th power of energy reflectivity.
example :
    let v := fun n => polarLift (p n) s (fun r : Fin (n+1) => openPacket g n (b n) r*
      Complex.exp (((r.val:ℂ)-b n)*k*Complex.I))
    let w := fun n => slabEvolution (U n) (t n) (v n)
    let ω := bandFrequency D k
    let R := ((1-Real.cos k)^2+(ω-|Real.sin k|)^2)/((1-Real.cos k)^2+(ω+|Real.sin k|)^2)
    Tendsto (fun n => ∑ i,‖w n i‖^2) atTop (𝓝 (R^j)) ∧
    Tendsto (fun n => cLength ((fun i => ∑ a,w n a*(coefficientEntry (U n) (t n) i a:ℂ))-
      ((R^j:ℝ):ℂ) • v n)) atTop (𝓝 0) :=
  ⟨physical_forward_mass hν he hs scale p hy hz g hg s hk hx hb ht hf j gap hn,
    physical_round_trip hν he hs scale p hy hz g hg s hk hx hb ht hf j gap hn⟩
end

section
open Filter SlabHeat3D.PacketTopology
open scoped SchwartzMap FourierTransform Topology Real

-- Check the signed restriction against the original Hessian matrix.
example {n M : ℕ} [NeZero M] {ν ε : ℝ} (hν : 0< ν) (he : 0≤ ε) (hs : 3*ε< ν^4)
    (x : SlabCoord (Site n M) → ℂ) (ξ : ℝ) :
    let A := hartreeEnergyRoot n M hν (by norm_num : (0:ℝ)≤1) he hs
    (fun i => ∫ t in Set.Ioi (0:ℝ),portTest (fullFaceTrace A) signedPorts 0 0 ξ (Pi.single i 1) x t)=
      (fun i => ∑ j,faceHessian A ξ i j*x j) :=
  signed_read_full hν he hs x ξ

open PacketTopology
variable {ν ℓ X T : ℝ} (hν : 0< ν) {m : ℕ → ℕ} [∀ n,NeZero (m n)]
    {ε : ℕ → ℝ} (he : ∀ n,0≤ ε n) (hs : ∀ n,3*ε n< ν^4)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (p : ∀ n,Face (m n)) {y z : WaveCircle}
    (hy : Tendsto (fun n => gridAngle (p n).1) atTop (𝓝 y))
    (hz : Tendsto (fun n => gridAngle (p n).2) atTop (𝓝 z))
    (g : 𝓢(ℝ,ℂ)) (hg : HasCompactSupport (fun u : ℝ => (𝓕 g) u))
    (s : Bool) {k : ℝ} (hk : Real.sin k≠0)
    {b : ℕ → ℝ} (hx : X ∈ Set.Ioo (0:ℝ) 1) (hb : Tendsto (fun n => b n/n) atTop (𝓝 X))
local notation "unitSpring" => (by norm_num : (0:ℝ)≤1)
local notation "U" => (fun n => hartreeEnergyRoot n (m n) hν unitSpring (he n) (hs n))
local notation "D" => limitingNormalMass ν y z
local notation "P" => (fun n => slabFlight (n:=n) hν (he n) (hs n) (p n) s k (b n) g)
local notation "τ" => impactTime D X s k
local notation "x" => (fun n => flightInput (P n) (p n))
variable (hT : 0≤ T) (J : ℕ)
    (gap : rayGap (limitingNormalMass ν y z) X T s k J ∈ Set.Ioo (0:ℝ) 1)
    {ρ : ℝ} (hw : ImpactWindows (limitingNormalMass ν y z) X T s k J ρ)
include scale hy hz hg hk hx hb hT gap hw

-- Both faces off the hit windows, and the opposite face inside each.
example :
    let mass := fun n v t => ∑ p,‖slabEvolution (U n) t (x n) (faceIndex (v,p))‖^2
    (∀ v,Tendsto (fun n => ∫ t in outsideImpacts n T ρ τ J,mass n v t) atTop (𝓝 0)) ∧
    (∀ i< J,Tendsto (fun n => ∫ t in impactInterval n (τ i) ρ,
      mass n (!(imageWall (firstWall s k) i)) t) atTop (𝓝 0)) := by
  simpa only [c_length_sq,cMass,faceSignal] using
    physical_impact_masses hν he hs scale p hy hz g hg s hk hx hb hT J gap hw

example (ξ : ℕ → ℝ) :
    Tendsto (fun n => cLength (signedRead (U n) (x n) (ξ n) (outsideImpacts n T ρ τ J)))
      atTop (𝓝 0) :=
  (physical_impact_reads hν he hs scale p hy hz g hg s hk hx hb hT J gap hw ξ).1

-- Expand the sign, kinetic time, microscopic interval and both unsigned
-- faces. First take the board limit at fixed half-width ρ.
example (hg1 : (∫ u,‖g u‖^2)=1) (l q : ℝ) (i : ℕ) (hi : i< J) :
    let W := fun n : ℕ => Set.Icc ((τ i-ρ)*n) ((τ i+ρ)*n)
    let sign : ℂ := if imageWall (firstWall s k) i then -1 else 1
    let phase := Complex.exp (((l/q*(ℓ*τ i):ℝ):ℂ)*Complex.I)
    ∃ err : ℕ → ℝ,Tendsto err atTop (𝓝 (|l/q| *(|ℓ| *ρ))) ∧
      ∀ᶠ n in atTop,cLength (signedRead (U n) (x n) (l*ε n^2/q) (W n)-
        (sign*phase) • (faceAction (U n) (x n) false (fun _ => 1) (W n)+
          faceAction (U n) (x n) true (fun _ => 1) (W n)))≤ err n :=
  physical_impact_freeze hν he hs scale p hy hz g hg s hk hx hb hT J gap hw hg1 l q i hi
end

section
open Filter SlabHeat3D.PacketTopology
open scoped SchwartzMap FourierTransform Topology Real

-- R6 (44) on a finite interval, and the stopped part of the same
-- signed half-line integral. In particular both constants are 1/2.
example {n M : ℕ} [NeZero M] {ν ε : ℝ} (hν : 0< ν) (he : 0≤ ε) (hs : 3*ε< ν^4)
    (v : SlabCoord (Site n M) → ℂ) {a b : ℝ} (ha : 0≤ a) (hab : a≤ b) (ξ : ℝ) :
    let A := hartreeEnergyRoot n M hν (by norm_num : (0:ℝ)≤1) he hs
    let B := fun t => slabAdjoint A t (slabEvolution A t v)
    faceAction A v false (fun _ => 1) (Set.Icc a b)+
      faceAction A v true (fun _ => 1) (Set.Icc a b)=(1/2:ℂ) • (B a-B b) ∧
    cLength (signedRead A v ξ (Set.Ioi b))≤(1/2)*cLength (slabEvolution A b v) :=
  ⟨both_read_interval hν he hs v hab,signed_read_tail hν he hs v ξ (ha.trans hab)⟩

open PacketTopology
variable {ν ℓ X T : ℝ} (hν : 0< ν) {m : ℕ → ℕ} [∀ n,NeZero (m n)]
    {ε : ℕ → ℝ} (he : ∀ n,0≤ ε n) (hs : ∀ n,3*ε n< ν^4)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (p : ∀ n,Face (m n)) {y z : WaveCircle}
    (hy : Tendsto (fun n => gridAngle (p n).1) atTop (𝓝 y))
    (hz : Tendsto (fun n => gridAngle (p n).2) atTop (𝓝 z))
    (g : 𝓢(ℝ,ℂ)) (hg : HasCompactSupport (fun u : ℝ => (𝓕 g) u))
    (s : Bool) {k : ℝ} (hk : Real.sin k≠0)
    {b : ℕ → ℝ} (hx : X ∈ Set.Ioo (0:ℝ) 1) (hb : Tendsto (fun n => b n/n) atTop (𝓝 X))
local notation "unitSpring" => (by norm_num : (0:ℝ)≤1)
local notation "U" => (fun n => hartreeEnergyRoot n (m n) hν unitSpring (he n) (hs n))
local notation "D" => limitingNormalMass ν y z
local notation "P" => (fun n => slabFlight (n:=n) hν (he n) (hs n) (p n) s k (b n) g)
local notation "τ" => impactTime D X s k
local notation "x" => (fun n => flightInput (P n) (p n))
local notation "R" => wallReflectivity D k
variable (hg1 : (∫ u,‖g u‖^2)=1)
include scale hy hz hg hk hx hb hg1

-- R6 (50), with the original record time q/ε². Expand the full signed
-- series, with i=j-1, the hit distance, and the input at its actual centre.
example (l q : ℝ) :
    let v := fun n => polarLift (p n) s (fun r : Fin (n+1) => openPacket g n (b n) r*
      Complex.exp (((r.val:ℂ)-b n)*k*Complex.I))
    let d := fun i : ℕ => ℓ*((firstSpan (firstWall s k) X+i)/normalTravel D k)
    let f := ∑' i : ℕ,((if imageWall (firstWall s k) i then (-1:ℂ) else 1)*
      Complex.exp (((l/q*d i:ℝ):ℂ)*Complex.I))*(((1-R)*R^i/2:ℝ):ℂ)
    Tendsto (fun n => cLength ((fun a => ∑ j,faceHessian (U n) (l/(q/ε n^2)) a j*v n j)-
      f • v n)) atTop (𝓝 0) := by
  simp only [div_div_eq_mul_div]
  exact physical_face_packet_limit hν he hs scale p hy hz g hg s hk hx hb hg1 l q
end

section
open Filter SlabHeat3D.PacketTopology
open scoped SchwartzMap FourierTransform Topology Real
open PacketTopology
variable {ν ℓ : ℝ} (hν : 0< ν) {m : ℕ → ℕ} [∀ n,NeZero (m n)]
    {ε : ℕ → ℝ} (he : ∀ n,0≤ ε n) (hs : ∀ n,3*ε n< ν^4)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "unitSpring" => (by norm_num : (0:ℝ)≤1)
local notation "U" => (fun n => hartreeEnergyRoot n (m n) hν unitSpring (he n) (hs n))
include scale

-- Check the precise (50) interface used by the original frame.
example (l q : ℝ) :
    ∃ g : 𝓢(ℝ,ℂ),HasCompactSupport (fun u : ℝ => (𝓕 g) u) ∧ (∫ u,‖g u‖^2)=1 ∧
      FacePacketPropagation g (fun n => faceHessian (U n) (l*ε n^2/q)) (faceImpactSymbol ν ℓ l q) := by
  obtain ⟨g,a,b⟩ := frame_envelope_exists
  exact ⟨g,a,b,physical_face_propagation hν he hs scale g a b l q⟩

-- Inner limit of (51) at fixed P, with the volume normalization expanded.
example (hm : Tendsto m atTop atTop) (l q : ℝ) {ι : Type*} [Fintype ι] (P : ι → SlabMode) :
    Tendsto (fun n => (∑ a,∑ b,‖faceHessian (U n) (l*ε n^2/q) a b-
      slabQuantize P a b‖^2)/slabVolume n (m n)) atTop
      (𝓝 (matrixSymbolEnergy (faceSymbolDifference (faceImpactSymbol ν ℓ l q) P))) :=
  (physical_face_polynomial_limit hν he hs scale hm l q P).2

-- The outer limit still needs the matrix approximation. Verify that this
-- is now the only missing input to the existing two-limit implication.
example (hm : Tendsto m atTop atTop) (l q : ℝ)
    {ι : ℕ → Type*} [∀ j,Fintype (ι j)] (P : ∀ j,ι j → SlabMode)
    (hp : Tendsto (fun j => matrixSymbolEnergy
      (faceSymbolDifference (faceImpactSymbol ν ℓ l q) (P j))) atTop (𝓝 0)) :
    Tendsto (fun j => limsup (fun n =>
      (Real.sqrt (slabVolume n (m n)))⁻¹*
        Real.sqrt (∑ a,∑ b,‖faceHessian (U n) (l*ε n^2/q) a b-
          slabQuantize (P j) a b‖^2)) atTop) atTop (𝓝 0) := by
  obtain ⟨g,a,b⟩ := frame_envelope_exists
  exact face_hs_approximation g b hm
    (Eventually.of_forall fun n => face_hessian_bound hν unitSpring (he n) (hs n) _)
    (physical_face_propagation hν he hs scale g a b l q) P hp
end

section
open Filter SlabHeat3D.PacketTopology
open scoped Topology Real ComplexConjugate

-- Check that these actual finite modes implement the four-variable
-- Fejér average of L, with the position coefficient evaluated at the row.
example {ν : ℝ} (hν : 0< ν) (ℓ l q : ℝ) (j : ℕ) (x : PacketPoint) (a b : Bool) :
    slabSymbol (faceFejer ν ℓ l q j) x a b=
      ∫ t,(frameKernel j x t:ℂ)*
        (∑ s,faceImpactSymbol ν ℓ l q (framePoint t) s*energyPolar s a*conj (energyPolar s b))
        ∂frameLaw :=
  face_fejer_value hν ℓ l q j x a b

example (ν ℓ l q : ℝ) (j : ℕ) (u : FejerIndex j × Bool × Bool) :
    ∃ p : ℤ,∃ c : ℂ,∀ X,(faceFejer ν ℓ l q j u).coeff X=c*fourier p (unitAngle X) :=
  fejer_mode_position _ _ _ _

-- Uniformity concerns the two-by-two symbol at this stage.
example {ν : ℝ} (hν : 0< ν) (ℓ l q : ℝ) :
    ∃ C : ℝ,∀ j x (v : Bool → ℂ),
      cLength (fun a => ∑ b,slabSymbol (faceFejer ν ℓ l q j) x a b*v b)≤ C*cLength v :=
  ⟨2,face_fejer_action_bound hν ℓ l q⟩

example {ν : ℝ} (hν : 0< ν) (ℓ l q : ℝ) :
    Tendsto (fun j => ∫ t,∑ a,∑ b,
      ‖polarSymbol (faceImpactSymbol ν ℓ l q (framePoint t)) a b-
        slabSymbol (faceFejer ν ℓ l q j) (framePoint t) a b‖^2 ∂frameLaw) atTop (𝓝 0) :=
  face_fejer_energy_limit hν ℓ l q

open PacketTopology
variable {ν ℓ : ℝ} (hν : 0< ν) {m : ℕ → ℕ} [∀ n,NeZero (m n)]
    {ε : ℕ → ℝ} (he : ∀ n,0≤ ε n) (hs : ∀ n,3*ε n< ν^4)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "unitSpring" => (by norm_num : (0:ℝ)≤1)
local notation "U" => (fun n => hartreeEnergyRoot n (m n) hν unitSpring (he n) (hs n))
include scale

-- R6 (51) in the original order, with q/ε² as record time. No
-- approximation or propagation hypothesis is supplied by the caller.
example (hm : Tendsto m atTop atTop) (l q : ℝ) :
    Tendsto (fun j => limsup (fun n =>
      (Real.sqrt (slabVolume n (m n)))⁻¹*
        Real.sqrt (∑ a,∑ b,‖faceHessian (U n) (l/(q/ε n^2)) a b-
          slabQuantize (faceFejer ν ℓ l q j) a b‖^2)) atTop) atTop (𝓝 0) := by
  simp only [div_div_eq_mul_div]
  exact physical_face_hs_approximation hν he hs scale hm l q
end

section
open Filter Fin.CommRing SlabHeat3D.PacketTopology
open scoped Topology Real

-- The periodic seam is included for both signs of the integer shift.
example {n L : ℕ} (p : 0< L) (h : L≤ n+1) (r : Fin (n+1)) (k : ℤ) :
    (∑ b,‖slideWeight L b r‖^2)=1 ∧
    (∑ b,‖slideWeight L b r-slideWeight L b (r+(k:Fin (n+1)))‖^2)≤2*|(k:ℝ)|/L :=
  ⟨slide_partition p h r,slide_commutator p h r k⟩

-- With counting measure on the physical energy coordinates the exact
-- Fourier mass factor must be the volume, including the end row.
example {n M : ℕ} [NeZero M] (v : SlabCoord (Site n M) → ℂ) :
    ∑ k,∑ i,‖gridPair v k i‖^2=((n:ℝ)+1)*(M:ℝ)^2*(∑ a,‖v a‖^2) :=
  grid_pair_energy v

variable {ν : ℝ} (hν : 0< ν) (ℓ l q : ℝ) (m : ℕ → ℕ) [∀ n,NeZero (m n)]
include hν

-- Use the matrix of (51) itself in the Euclidean operator norm.
example (j : ℕ) :
    let P := faceFejer ν ℓ l q j
    limsup (fun n =>
      ‖(Matrix.toEuclideanLin (slabQuantize (n:=n) (M:=m n) P :
        Matrix (SlabCoord (Site n (m n))) (SlabCoord (Site n (m n))) ℂ)).toContinuousLinearMap‖)
      atTop≤(⨆ x,‖energyOp (slabSymbol P x)‖) ∧
      (⨆ x,‖energyOp (slabSymbol P x)‖)≤2 :=
  physical_quantized_bound hν ℓ l q j m

-- A common constant for the products in (52), with the size threshold
-- inside the quantifier over j.
example : ∃ C : ℝ,∀ j,∀ᶠ n in atTop,∀ v : SlabCoord (Site n (m n)) → ℂ,
    cLength (fun a => ∑ b,slabQuantize (faceFejer ν ℓ l q j) a b*v b)≤ C*cLength v :=
  ⟨3,fun j => physical_quantized_eventually hν ℓ l q j m (by norm_num)⟩
end

section
open Filter Matrix SlabHeat3D.PacketTopology
open scoped Topology Real MatrixOrder
variable {n M : ℕ} [NeZero M] {ν ε : ℝ} (hν : 0< ν) (he : 0≤ ε) (hs : 3*ε< ν^4)
local notation "oneSpring" => (by norm_num : (0:ℝ)≤1)
local notation "U" => hartreeEnergyRoot n M hν oneSpring he hs
local notation "J" => SlabCoord (Site n M)

-- Bare means zero Hartree shift and the closing bonds restored.
example :
    (Real.sqrt (slabVolume n M))⁻¹*
      Real.sqrt (∑ i,∑ j,(physicalHartree n M hν oneSpring he hs i j-
        torusHartree ν 1 0 (0 : Field n M) i j)^2)≤
      3*ε*(1/ν^2)+2*Real.sqrt (1/((n:ℝ)+1)) :=
  normalized_stiffness_bound hν he hs

-- Check the physical two-block matrix, divided by the square root of
-- the site volume. The momentum block is included on both sides.
example :
    hsDistance (fun a b => (chartEntry U a b:ℂ))
      (fun a b => (chartEntry (CFC.sqrt (torusHartree ν 1 0 (0 : Field n M))) a b:ℂ))≤
      (3*ε*(1/ν^2)+2*Real.sqrt (1/((n:ℝ)+1)))/ν :=
  chart_hs_bound hν he hs

include hν in
example (v : J → ℂ) (k : SlabGrid n M) (i : Bool) :
    gridPair (complexChart (bareRoot ν n M) *ᵥ v) k i=
      (if i then 1 else (Real.sqrt (limitingNormalMass ν (gridAngle k.2.1) (gridAngle k.2.2)+
        2-2*(fourier 1 (gridAngle k.1)).re):ℂ))*gridPair v k i := by
  have a := bare_chart_multiplier hν v k i
  unfold bareSymbol at a
  rw [Finset.sum_eq_single i] at a
  · rw [if_pos rfl] at a
    exact a
  · intro j _ h
    rw [if_neg (Ne.symm h),zero_mul]
  · simp
end

section
open Filter Matrix
open scoped Topology Real
variable {ν ℓ : ℝ} (hν : 0< ν) {m : ℕ → ℕ} [∀ n,NeZero (m n)]
    {ε : ℕ → ℝ} (he : ∀ n,0≤ ε n) (hs : ∀ n,3*ε n< ν^4)
local notation "oneSpring" => (by norm_num : (0:ℝ)≤1)
local notation "U" => (fun n => hartreeEnergyRoot n (m n) hν oneSpring (he n) (hs n))
local notation "B" => (fun n => bareRoot ν n (m n))

-- Common bounds on both matrices before taking momentum rows.
example (l q : ℝ) :
    (∀ n,‖energyOp (chartProduct (U n) (faceHessian (U n) (l*ε n^2/q)))‖≤
      forwardCost ν 1*(1/2)*forwardCost ν 1) ∧
    (∀ j,∀ᶠ n in atTop,‖energyOp (chartProduct (B n) (slabQuantize (faceFejer ν ℓ l q j)))‖≤
      forwardCost ν 1*3*forwardCost ν 1) :=
  physical_product_bounds hν he hs l q

-- Expand both products, keeping the actual signed kernel at λ/t and
-- the same position-dependent quantization as (51).
example (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hm : Tendsto m atTop atTop) (l q : ℝ) :
    Tendsto (fun j => limsup (fun n => hsDistance
      (complexChart (U n)*Matrix.of (faceHessian (U n) (l/(q/ε n^2)))*complexChart (U n))
      (complexChart (B n)*Matrix.of (slabQuantize (n:=n) (M:=m n) (faceFejer ν ℓ l q j))*complexChart (B n)))
      atTop) atTop (𝓝 0) := by
  simp only [div_div_eq_mul_div]
  exact physical_product_limit hν he hs scale hm l q
end

section
open Filter Matrix
open scoped Topology Real
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix J J ℂ

-- In original coordinates, each Y row reads momentum. The sign on
-- the right acts on its input, even for off-diagonal covariance.
example (C F : Mat) (i j : I) :
    recordBracket C F true true (i,j) =
      ∑ b,∑ a,F (.inr i) a*C a b*(F (.inr j) b*
        (Sum.elim (fun _ => (1:ℂ)) (fun _ => -1) b)) := by
  rw [record_bracket_entry]
  apply Finset.sum_congr rfl
  intro b _
  cases b <;> simp [reverseColumns,energyIndex,momentumSign]

example (C F : Mat) (i j : I) :
    recordBracket C F false false (i,j)=C (.inl i) (.inl j) := by
  simp [recordBracket,pairSlice,energyIndex]

-- Spell out the two cross contractions on the same site pair.
example (C F : Mat) :
    let R := recordBracket C F
    signedContraction C F =
      (∑ i : I,∑ j : I,
        (6*C (.inl i) (.inl j)^3*R true true (i,j)+
          18*C (.inl i) (.inl j)^2*R false true (i,j)*R true false (i,j)))/
        (slabVolume n M:ℂ) := by
  rw [signed_contraction_formula]
  simp [Fintype.sum_prod_type,recordBracket,pairSlice,energyIndex]

variable {ν ε : ℝ} (hν : 0< ν) (he : 0≤ ε) (hs : 3*ε< ν^4)
local notation "oneSpring" => (by norm_num : (0:ℝ)≤1)
local notation "U" => hartreeEnergyRoot n M hν oneSpring he hs
local notation "K" => physicalHartree n M hν oneSpring he hs

example (ξ : ℝ) (a b : J) :
    IntegrableOn (nativeIntegrand U ξ a b) (Ioi 0) ∧
      (∫ t in Ioi (0:ℝ),nativeIntegrand U ξ a b t)=
        (complexChart U*Matrix.of (faceHessian U ξ)*complexChart U) a b :=
  ⟨(native_face_identification hν he hs ξ).1 a b,
    congrFun (congrFun (native_face_identification (n:=n) (M:=M) hν he hs ξ).2 a) b⟩

example {u : ℝ} (hu : 0≤ u) :
    PairBound (nativeTwoTime U K⁻¹ u) ((1+1/ν)^2) :=
  native_two_time_bound hν he hs hu
end

section
open Filter Matrix
open scoped Topology Real
variable {ν ℓ : ℝ} (hν : 0< ν) {m : ℕ → ℕ} [∀ n,NeZero (m n)]
    {ε : ℕ → ℝ} (he : ∀ n,0≤ ε n) (hs : ∀ n,3*ε n< ν^4)
local notation "oneSpring" => (by norm_num : (0:ℝ)≤1)
local notation "U" => (fun n => hartreeEnergyRoot n (m n) hν oneSpring (he n) (hs n))
local notation "B" => (fun n => bareRoot ν n (m n))
local notation "K" => (fun n => physicalHartree n (m n) hν oneSpring (he n) (hs n))

-- At t=q/ε², both long legs have the same λ/t. Keep E(u)Σ.
example (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hm : Tendsto m atTop atTop) (l q : ℝ) {u : ℝ} (hu : 0≤ u) :
    Tendsto (fun j => limsup (fun n =>
      ‖signedContraction (nativeTwoTime (U n) (K n)⁻¹ u) (nativeFace (U n) (l/(q/ε n^2)))-
        signedContraction (nativeTwoTime (U n) (K n)⁻¹ u)
          (complexChart (B n)*Matrix.of (slabQuantize (faceFejer ν ℓ l q j))*complexChart (B n))‖)
      atTop) atTop (𝓝 0) := by
  simp only [div_div_eq_mul_div]
  exact native_record_limit hν he hs scale hm l q
    (fun n => nativeTwoTime (U n) (K n)⁻¹ u)
    (fun n => native_two_time_bound hν (he n) (hs n) hu)
end

section
open Matrix Filter
open scoped Topology Real
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "oneSpring" => (by norm_num : (0:ℝ)≤1)
variable {ν ε : ℝ} (hν : 0< ν) (he : 0≤ ε) (hs : 3*ε< ν^4)
local notation "U" => hartreeEnergyRoot n M hν oneSpring he hs
local notation "K" => physicalHartree n M hν oneSpring he hs
local notation "D" => torusHartree ν 1 0 (0 : Field n M)

-- Check the actual periodic initialization and undamped generator.
example : periodicTwoTime (n:=n) (M:=M) ν 0=
    complexStiffness (Matrix.fromBlocks D⁻¹ 0 0 (1 : Matrix I I ℝ)) := by
  rw [periodicTwoTime,shortCov,short_prop_zero,Matrix.one_mul]
  rfl

example (x : J → ℝ) (t : ℝ) :
    let y := fun r => shortProp (shortDrift D 0) r *ᵥ x
    HasDerivAt y (Sum.elim (fun i => y t (.inr i))
      (fun i => -(D *ᵥ (fun j => y t (.inl j))) i)) t := by
  intro y
  apply (short_prop_deriv (shortDrift D 0) x t).congr_deriv
  funext a
  cases a with
  | inl i => exact short_drift_q _ _ _ _
  | inr i => simp only [short_drift_p,Pi.zero_apply,zero_mul,sub_zero,Sum.elim_inr,y]

-- The damped board on the left is the native E(u)Σ. Both coordinate
-- types enter the sum. Divide by sites, including both end layers.
example {u : ℝ} (hu : 0≤ u) :
    Real.sqrt ((∑ i : J,∑ j : J,‖nativeTwoTime U K⁻¹ u i j-periodicTwoTime ν u i j‖^2)/
      (((n:ℝ)+1)*(M:ℝ)^2))≤ shortCovarianceCost ν*(1+u)*(ε+Real.sqrt (1/((n:ℝ)+1))) :=
  short_covariance_distance hν he hs hu

example (l t : ℝ) {T : ℝ} (ht : 0≤ T) :
    let P := nativeFace U (l/t)
    ‖(∫ u in (0:ℝ)..T,signedContraction (nativeTwoTime U K⁻¹ u) P)-
      (∫ u in (0:ℝ)..T,signedContraction (periodicTwoTime ν u) P)‖≤
      shortContractionCost ν*(T+T^2)*(ε+Real.sqrt (1/((n:ℝ)+1))) :=
  short_integral_comparison hν he hs _ ht
end

section
open Filter Matrix
open scoped Topology Real
local notation "oneSpring" => (by norm_num : (0:ℝ)≤1)

-- R5 (41), with both exponents and no restriction on record frequency.
example {ν b A : ℝ} (p : 0< ν) (hb : 0≤ b) (ha : 0≤ A) :
    ∃ E C : ℝ, 0< E ∧ 3*E< ν^4 ∧ 0< C ∧
    ∀ (n M : ℕ) [NeZero M], (n:ℝ)≤ A*M →
    ∀ (ε : ℝ) (hε : 0≤ ε) (_ : ε≤ E) (s : 3*ε< ν^4) (ξ u : ℝ), 0≤ u → u≤ b*n →
      let W := hartreeEnergyRoot n M p oneSpring hε s
      let H := physicalHartree n M p oneSpring hε s
      ‖signedContraction (nativeTwoTime W H⁻¹ u) (nativeFace W ξ)‖≤
        C*((1+u)^(-(7/6):ℝ)+(1+u)^(-(7/3):ℝ)) :=
  native_record_decay p hb ha

-- Unfold the exponential, time limits and the sole internal covariance
-- replacement. This is still before integration in l and t.
example {ν b A : ℝ} (p : 0< ν) (hb : 0≤ b) (ha : 0≤ A) :
    ∃ E C : ℝ, 0< E ∧ 3*E< ν^4 ∧ 0< C ∧
    ∀ (n M : ℕ) [NeZero M], (n:ℝ)≤ A*M →
    ∀ (ε : ℝ) (hε : 0≤ ε) (_ : ε≤ E) (s : 3*ε< ν^4) (l t T : ℝ),
      0≤ T → T≤ t → t≤ b*n →
      let W := hartreeEnergyRoot n M p oneSpring hε s
      let H := physicalHartree n M p oneSpring hε s
      ‖(∫ u in (0:ℝ)..t,Complex.exp (((l/t*u:ℝ):ℂ)*Complex.I)*
        signedContraction (nativeTwoTime W H⁻¹ u) (nativeFace W (l/t)))-
        (∫ u in (0:ℝ)..T,signedContraction (periodicTwoTime ν u) (nativeFace W (l/t)))‖≤
        12*C*((1+T)^(-(1/6):ℝ)+min 2 (|l/t| *T))+
          shortContractionCost ν*(T+T^2)*(ε+Real.sqrt (1/((n:ℝ)+1))) :=
  native_inner_comparison p hb ha

variable {ν ℓ : ℝ} (hν : 0< ν) {m : ℕ → ℕ} [∀ n,NeZero (m n)]
    {ε : ℕ → ℝ} (he : ∀ n,0≤ ε n) (hs : ∀ n,3*ε n< ν^4)
local notation "U" => (fun n => hartreeEnergyRoot n (m n) hν oneSpring (he n) (hs n))
local notation "B" => (fun n => bareRoot ν n (m n))

-- The (42) covariance now enters the ordered approximation near (52)
-- without a supplied covariance bound.
example (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hm : Tendsto m atTop atTop) (l q : ℝ) {u : ℝ} (hu : 0≤ u) :
    Tendsto (fun j => limsup (fun n =>
      ‖signedContraction (periodicTwoTime ν u) (nativeFace (U n) (l/(q/ε n^2)))-
        signedContraction (periodicTwoTime ν u)
          (complexChart (B n)*Matrix.of (slabQuantize (faceFejer ν ℓ l q j))*complexChart (B n))‖)
      atTop) atTop (𝓝 0) := by
  simp only [div_div_eq_mul_div]
  exact periodic_record_limit hν he hs scale hm l q hu
end

-- R3 (17) and R5 (39)–(42). Check the real frequency, sign and mass,
-- then put the time-domain site sum back over the area.
section
open Filter
open scoped Topology Real
local notation "oneSpring" => (by norm_num : (0:ℝ)≤1)

example {t : ℝ} (ht : 0< t) :
    IsProbabilityMeasure ((volume : Measure ℝ).withDensity
      (fun x => ENNReal.ofReal (t/(2*π)*Real.sinc (t*x/2)^2))) :=
  record_probability ht

example {t : ℝ} (ht : 0< t) (s : ℝ) :
    (∫ l : ℝ,Complex.exp (((l/t*s:ℝ):ℂ)*Complex.I) ∂recordFrequency 1)=
      ((max 0 (1-|s|/t):ℝ):ℂ) := record_fourier_unit ht s

example {δ n t T : ℝ} (hd : 0< δ) (hn : 0< n) (ht : δ*n≤ t) (hT : 1≤ T) :
    (∫ l,min 2 (|l/t| *T) ∂recordFrequency 1)≤
      (20/δ+40)*(T/n*Real.log (2+n)) :=
  phase_average hd hn ht hT

example {n M : ℕ} [NeZero M] {ν ε t : ℝ} (p : 0< ν) (he : 0≤ ε)
    (hs : 3*ε< ν^4) (ht : 0< t) :
    let W := hartreeEnergyRoot n M p oneSpring he hs
    let H := physicalHartree n M p oneSpring he hs
    Integrable (rawQuarticKernel W H t) (quarticTimes t) ∧
    rawQuartic W H t=((((n:ℝ)+1)*(M:ℝ)^2:ℝ):ℂ)*
      (∫ l, (∫ u in (0:ℝ)..t,portPhase (l/t) u*
        signedContraction (nativeTwoTime W H⁻¹ u) (nativeFace W (l/t))) ∂recordFrequency 1) :=
  raw_quartic_identity p he hs ht

example {ν δ b A ℓ : ℝ} (p : 0< ν) (hd : 0< δ)
    (hb : δ≤ b) (ha : 0≤ A) (hl : 0<ℓ) :
    ∃ C : ℝ,0< C ∧
    ∀ (ε : ℕ → ℝ) (m : ℕ → ℕ) [∀ n,NeZero (m n)] (he : ∀ n,0≤ ε n),
      Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ) →
      (∀ᶠ n : ℕ in atTop,(n:ℝ)≤ A*m n) →
      ∀ᶠ n : ℕ in atTop,∃ hs : 3*ε n< ν^4,∀ z T : ℝ,0< z → 1≤ T → T≤ δ*n →
        let W := hartreeEnergyRoot n (m n) p oneSpring (he n) hs
        let H := physicalHartree n (m n) p oneSpring (he n) hs
        RecordIntegrable z (δ*n) (b*n) (recordInner W H) ∧
        RecordIntegrable z (δ*n) (b*n) (periodicInner ν W T) ∧
        ‖((ε n^2/(m n:ℝ)^2:ℝ):ℂ)*
          (∫ t in δ*n..b*n,((z^2*t*Real.exp (-z*t):ℝ):ℂ)*rawQuartic W H t)-
          ((ε n^2*((n:ℝ)+1):ℝ):ℂ)*recordAverage z (δ*n) (b*n) (periodicInner ν W T)‖≤
          C*(T^(-(1/6):ℝ)+(T+T^2)*(ε n+Real.sqrt (1/((n:ℝ)+1)))+
            T/n*Real.log (2+n)) := by
  obtain ⟨C,hC,h⟩ := quartic_window_error p hd hb ha hl
  refine ⟨C,hC,?_⟩
  intro ε m inst he scale aspect
  filter_upwards [h ε m he scale aspect,eventually_gt_atTop (0:ℕ)] with n hn hn'
  obtain ⟨hs,g⟩ := hn
  refine ⟨hs,?_⟩
  intro z T hz hT ht
  have c := g z T hz hT ht
  dsimp only at c
  rw [←quartic_area_identity p (he n) hs
    (mul_pos hd (show (0:ℝ)< n by exact_mod_cast hn'))
    (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg n)) z] at c
  exact c
end

-- R1 (4) back in the original middle window. Check the momentum row,
-- reversal, both crossed terms, the internal term and the y-variable.
section
open Filter
open scoped Topology
variable {n M : ℕ} [NeZero M] {ν ε : ℝ} (p : 0< ν) (he : 0≤ ε) (hs : 3*ε< ν^4)
local notation "oneSpring" => (by norm_num : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M p oneSpring he hs
local notation "H" => physicalHartree n M p oneSpring he hs
local notation "cH" => hartreeProfile n M p oneSpring he hs
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)

example {t : ℝ} (ht : 0≤ t) :
    MeasurePreserving (recordEndpoint W t)
      ((referenceGibbs W).prod (bathLaw M)) (referenceGibbs W) ∧
    (fun z => referencePath W z t)=ᵐ[(referenceGibbs W).prod (bathLaw M)] recordEndpoint W t :=
  ⟨record_endpoint_law p he hs ht,record_path_ae p he hs t⟩

example {a : ℝ} (ha : 0≤ a) (i : I) (x : Phase n M) :
    fderiv ℝ (harmonicTransition W a (fun y => (sigma y.2:ℂ))) x (momentumDirection i)=
      ∑ j : J,instantRecord W a (.inr i) j*(energyChart 1 x j:ℂ) := by
  rw [←show recordSource W a=harmonicTransition W a (fun y => (sigma y.2:ℂ)) from rfl,
    record_momentum_native p he hs ha]
  simp only [dotProduct,Complex.ofReal_sum,Complex.ofReal_mul,record_row_cast]

example {a : ℝ} (ha : 0≤ a) (i : I) :
    (∫ x : Phase n M,(x.1 i:ℂ)*fderiv ℝ (recordSource W a) x (momentumDirection i)
      ∂referenceGibbs W)=∑ j,(H⁻¹ i j:ℂ)*instantRecord W a (.inr i) (.inl j) :=
  record_d_native p he hs ha i

example {a b u : ℝ} (ha : 0≤ a) (hb : 0≤ b) (hu : 0≤ u) :
    let C := nativeTwoTime W H⁻¹ u
    let P := instantRecord W a
    let R := (reverseColumns (instantRecord W b))ᵀ
    let F := fun t => hartreePerturbation cH (harmonicTransition W t (fun x => (sigma x.2:ℂ)))
    (∫ x,harmonicTransition W u (F a) (momentumReverse x)*F b x ∂referenceGibbs W)=
      ∑ ij : I × I, (6*C (.inl ij.1) (.inl ij.2)^3*(P*C*R) (.inr ij.1) (.inr ij.2)+
        18*C (.inl ij.1) (.inl ij.2)^2*(C*R) (.inl ij.1) (.inr ij.2)*
          (P*C) (.inr ij.1) (.inl ij.2)+
        18*recordD W a ij.1*recordD W b ij.2*C (.inl ij.1) (.inl ij.2)^2) := by
  intro C P R F
  rw [Finset.sum_add_distrib]
  exact (reference_record_pair p he hs ha hb hu).2

example {z : ℝ} (a b : ℝ) :
    middleReading z a b (referenceSimplex W cH)=
      ∫ y in z*a..z*b,((y*Real.exp (-y):ℝ):ℂ)*
        (∫ s in (0:ℝ)..(y/z),((1-z*s/y:ℝ):ℂ)*
          ((∫ v : ℝ × ℝ,if v.1+v.2< s then
            referenceRecordPair W cH v.1 v.2 (s-(v.1+v.2)) else 0 ∂outerTimes)/
              ((M:ℂ)^2))) := by
  have e (s y : ℝ) : s/(y/z)=z*s/y := by
    rw [div_div_eq_mul_div,mul_comm s z]
  simp only [middleReading,tentReading,referenceSimplex,simplexSlice,area,
    Complex.ofReal_pow,Complex.ofReal_natCast,e]

example {δ b A ℓ : ℝ} (hd : 0< δ) (hb : δ≤ b) (ha : 0≤ A) (hl : 0<ℓ) :
    ∃ C : ℝ,0< C ∧
    ∀ (e : ℕ → ℝ) (m : ℕ → ℕ) [∀ n,NeZero (m n)] (h : ∀ n,0≤ e n),
      Tendsto (fun n : ℕ => (n:ℝ)*e n^2) atTop (𝓝 ℓ) →
      (∀ᶠ n : ℕ in atTop,(n:ℝ)≤ A*m n) →
      ∀ᶠ n : ℕ in atTop,∃ s : 3*e n< ν^4,∀ z T : ℝ,0< z → 1≤ T → T≤ δ*n →
        let U := hartreeEnergyRoot n (m n) p oneSpring (h n) s
        let K := physicalHartree n (m n) p oneSpring (h n) s
        let c := hartreeProfile n (m n) p oneSpring (h n) s
        ‖(e n:ℂ)^2*(middleReading z (δ*n) (b*n) (referenceSimplex U c)-
            (∫ t in δ*n..b*n,(recordWeight z t:ℂ)*
              (∫ v,recordTimeWeight t v*
                quadraticSiteSum U (nativeTwoTime U K⁻¹ v.1) v.2.1 v.2.2 ∂quarticTimes t))/
                (area (m n):ℂ))-
          ((e n^2*((n:ℝ)+1):ℝ):ℂ)*recordAverage z (δ*n) (b*n) (periodicInner ν U T)‖≤
          C*(T^(-(1/6):ℝ)+(T+T^2)*(e n+Real.sqrt (1/((n:ℝ)+1)))+
            T/n*Real.log (2+n)) :=
  reference_window_error p hd hb ha hl
end

-- R1 covariance column, signed R5 (37), duration cost (38), and (42).

section
open Filter
open scoped Topology
variable {n M : ℕ} [NeZero M] {ν ε : ℝ} (p : 0< ν) (he : 0≤ ε) (hs : 3*ε< ν^4)
local notation "oneSpring" => (by norm_num : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M p oneSpring he hs
local notation "H" => physicalHartree n M p oneSpring he hs
local notation "cH" => hartreeProfile n M p oneSpring he hs
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)

example (i : I) :
    decodeEnergy W⁻¹ (energyTestRow W (siteTestRow i))=((fun j => H⁻¹ j i),0) :=
  internal_initial p he hs i

example (i : I) {a : ℝ} (ha : 0≤ a) :
    internalPrimitive W i a=
      (∫ x : Phase n M,((x.1 i^2-cH i:ℝ):ℂ)*recordSource W a x ∂referenceGibbs W) ∧
    HasDerivAt (internalPrimitive W i)
      (-2*(∫ x : Phase n M,(x.1 i:ℂ)*fderiv ℝ (recordSource W a) x
        (momentumDirection i) ∂referenceGibbs W)) a ∧
    internalPrimitive W i 0=0 ∧
    (∫ t,‖internalPrimitive W i t‖ ∂positiveTimes)≤1/(2*ν^2) :=
  ⟨internal_primitive_pair p he hs i ha,
    (internal_adjoint p he hs i ha).2 ▸ internal_derivative p he hs i a,
    internal_zero p he hs i,(internal_primitive_mass p he hs i).2⟩

example (i j : I) {t u : ℝ} (ht : 0< t) (hu : 0≤ u) :
    (∫ v : ℝ × ℝ,((max 0 (1-|u+(v.1+v.2)|/t):ℝ):ℂ)*
      (recordD W v.1 i*recordD W v.2 j) ∂outerTimes)=
    (if 0< t-u then ∫ a in (0:ℝ)..(t-u),
      internalPrimitive W i a*internalPrimitive W j (t-u-a) else 0)/(4*(t:ℂ)) := by
  refine (signed_tent_fold p he hs i j ht hu).trans ?_
  rw [positiveFold,posConvolution,Set.indicator]
  change (if t-u ∈ Set.Ioi 0 then _ else _) / _ = _
  simp only [Set.mem_Ioi]
  split <;> rfl

example {δ b α R L : ℝ} (hd : 0< δ) (hb : δ≤ b)
    (ha : 0< α) (hr : α≤ R) (hn : 0<(n:ℝ))
    (hl : 0<(n:ℝ)*ε^2) (hu : (n:ℝ)*ε^2≤ L) :
    let z := α*ε^2
    ‖(ε:ℂ)^2*((∫ t in δ*n..b*n,((z^2*t*Real.exp (-z*t):ℝ):ℂ)*
      timeQuadratic W H t)/((M:ℂ)^2))‖≤
    (2*quadraticCost ν*b*R^2*L^3)*(1/(n:ℝ)) := by
  simpa only [quadraticWindow,recordWeight,area,Complex.ofReal_pow,Complex.ofReal_natCast]
    using quadratic_scaled_le (M:=M) p he hs hd hb ha hr hn hl hu

example {δ b A ℓ R : ℝ} (hd : 0< δ) (hb : δ≤ b) (ha : 0≤ A) (hl : 0<ℓ) :
    ∃ C : ℝ,0< C ∧
    ∀ (e : ℕ → ℝ) (m : ℕ → ℕ) [∀ n,NeZero (m n)] (h : ∀ n,0≤ e n),
      Tendsto (fun n : ℕ => (n:ℝ)*e n^2) atTop (𝓝 ℓ) →
      (∀ᶠ n : ℕ in atTop,(n:ℝ)≤ A*m n) →
      ∀ᶠ n : ℕ in atTop,∃ s : 3*e n< ν^4,∀ α T : ℝ,0< α → α≤ R → 1≤ T → T≤ δ*n →
        let z := α*e n^2
        let U := hartreeEnergyRoot n (m n) p oneSpring (h n) s
        let c := hartreeProfile n (m n) p oneSpring (h n) s
        ‖(e n:ℂ)^2*middleReading z (δ*n) (b*n) (referenceSimplex U c)-
          ((e n^2*((n:ℝ)+1):ℝ):ℂ)*(∫ t in δ*n..b*n,((z^2*t*Real.exp (-z*t):ℝ):ℂ)*
            frequencyMean (fun r l => ∫ u in (0:ℝ)..T,
              signedContraction (periodicTwoTime ν u) (nativeFace U (l/r))) t)‖≤
          C*(1/(n:ℝ)+(T^(-(1/6):ℝ)+(T+T^2)*(e n+Real.sqrt (1/((n:ℝ)+1)))+
            T/n*Real.log (2+n))) :=
  reference_approximation p hd hb ha hl
end

-- R6 (52). Check the physical line against the signed polarizations,
-- with both inverse energy factors, and the order of the two limits.
section
open Filter Matrix PacketTopology
open scoped Topology ComplexConjugate
variable {n M : ℕ} [NeZero M] {ν : ℝ} (p : 0< ν)
local notation "J" => SlabCoord (Site n M)
local notation "oneSpring" => (by norm_num : (0:ℝ)≤1)

example (u : ℝ) (v : J → ℂ) (k : SlabGrid n M) (i : Bool) :
    let w := (bareFrequency ν (gridPoint 0 k):ℂ)
    let a := fun b : Bool => if b then 1 else w⁻¹
    let e := fun s b : Bool =>
      (if b then (if s then -Complex.I else Complex.I) else 1)/(Real.sqrt 2:ℂ)
    gridPair (complexStiffness
      (shortProp (shortDrift (barePeriodic ν n M) 0) u *
        shortChart (barePeriodic ν n M)⁻¹) *ᵥ v) k i=
      ∑ j,(a i*(∑ s : Bool,Complex.exp
        (-Complex.I*(if s then 1 else -1)*w*u)*e s i*conj (e s j))*a j)*gridPair v k j := by
  simpa only [periodicTwoTime,shortCov,lineSymbol,inverseScale,polarSymbol,lineRate,
    waveSign,energyPolar,apply_ite Complex.ofReal,Complex.ofReal_one,Complex.ofReal_neg]
    using periodic_line_action p u v k i

example (C : SpatialPolynomial) (a b : J) :
    C.matrix a b=∑ t,if packetMomentum a=(C.terms t).output ∧
      b=energyIndex (C.terms t).input (packetSite a+modeStep (C.terms t) n M)
      then (C.terms t).coeff 0 else 0 := by
  unfold SpatialPolynomial.matrix slabQuantize
  apply Finset.sum_congr rfl
  intro t _
  rw [modeMatrix,C.fixed,←ite_and]

example {u η : ℝ} (hu : 0≤ u) (hη : 0< η) :
    ∃ C D : SpatialPolynomial,
      (∀ x i j,‖lineSymbol ν u x i j-slabSymbol C.terms x i j‖≤ η) ∧
      (∀ x i j,‖bareSymbol ν x i j-slabSymbol D.terms x i j‖≤ η) ∧
      ∀ {ℓ : ℝ} (ε : ℕ → ℝ) (m : ℕ → ℕ) [∀ n,NeZero (m n)] (he : ∀ n,0≤ ε n),
        Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ) →
        Tendsto m atTop atTop → ∀ l τ : ℝ,
        ∀ᶠ j in atTop,∀ᶠ n in atTop,∃ hs : 3*ε n< ν^4,
          let U := hartreeEnergyRoot n (m n) p oneSpring (he n) hs
          let L : Matrix (SlabCoord (Site n (m n))) (SlabCoord (Site n (m n))) ℂ :=
            slabQuantize (faceFejer ν ℓ l τ j)
          let R := recordBracket C.matrix (D.matrix*L*D.matrix)
          let Q := R false false
          ‖signedContraction (periodicTwoTime ν u) (nativeFace U (l*ε n^2/τ))-
            (∑ z, (6*Q z^3*R true true z+18*Q z^2*R false true z*R true false z))/
              (slabVolume n (m n):ℂ)‖≤ η := by
  obtain ⟨C,D,c,d,h⟩ := finite_shift_reduction p hu hη
  refine ⟨C,D,c,d,?_⟩
  intro ℓ ε m inst he scale hm l τ
  filter_upwards [h ε m he scale hm l τ] with j hj
  filter_upwards [hj] with n hn
  obtain ⟨hs,r⟩ := hn
  refine ⟨hs,?_⟩
  dsimp only at r ⊢
  rw [signed_contraction_formula C.matrix] at r
  exact r
end

-- R6 (52). Check displacement orientation, the nonconjugated right
-- row at minus k, and the full volume average for fixed polynomials.
section
open Filter Matrix PacketTopology
open scoped Topology ComplexConjugate
local notation "Sym" => PacketPoint → Matrix Bool Bool ℂ
local notation "oneSpring" => (by norm_num : (0:ℝ)≤1)

example (f : PacketPoint → ℂ) (X : ℝ) (h : ℤ × ℤ × ℤ) :
    localCoefficient f X h=
      ∫ k : WaveCircle × WaveCircle × WaveCircle,
        f (X,k)*conj (fourier h.1 k.1*(fourier h.2.1 k.2.1*fourier h.2.2 k.2.2))
          ∂waveHaar.prod (waveHaar.prod waveHaar) := rfl

example (C F : Sym) (s t : Bool) (X : ℝ) (k : SlabWave) :
    localBracket C F s t (X,k)=
      ∑ b,∑ a,(if s then F (X,k) s a else (1 : Matrix Bool Bool ℂ) s a)*
        C (X,k) a b*(if t then F (X,-k) t b*(if b then -1 else 1)
          else (1 : Matrix Bool Bool ℂ) t b) := by
  cases s <;> cases t <;>
    simp only [localBracket,if_true,Bool.false_eq_true,if_false,Matrix.mul_apply,
      Matrix.transpose_apply,turnSymbol,reverseWave,Finset.sum_mul] <;> rfl

example (C F : Sym) (X : ℝ) :
    let R := fun s t => localCoefficient (localBracket C F s t) X
    let Q := R false false
    localContraction C F X=
      6*(∑' h,Q h^3*R true true h)+18*(∑' h,Q h^2*R false true h*R true false h) := by
  dsimp only [localContraction,localFour]
  simp only [pow_succ,pow_zero,one_mul]

example {m : ℕ → ℕ} [∀ n,NeZero (m n)] (hm : Tendsto m atTop atTop)
    (C D : SpatialPolynomial) (ν ℓ l τ : ℝ) (j : ℕ) :
    Tendsto (fun n =>
      let L : Matrix (SlabCoord (Site n (m n))) (SlabCoord (Site n (m n))) ℂ :=
        slabQuantize (faceFejer ν ℓ l τ j)
      let R := recordBracket C.matrix (D.matrix*L*D.matrix)
      let Q := R false false
      (∑ z,(6*Q z^3*R true true z+18*Q z^2*R false true z*R true false z))/
        (slabVolume n (m n):ℂ)) atTop
      (𝓝 (∫ X in (0:ℝ)..1,localContraction (spatialSymbol C)
        (fun x => spatialSymbol D x*
          (show Matrix Bool Bool ℂ from slabSymbol (faceFejer ν ℓ l τ j) x)*spatialSymbol D x) X)) := by
  refine (fixed_shift_limit hm C D ν ℓ l τ j).congr fun n => ?_
  exact signed_contraction_formula _ _

example {ν u η : ℝ} (p : 0< ν) (hu : 0≤ u) (e : 0< η) :
    ∃ C D : SpatialPolynomial,
      (∀ x i j,‖lineSymbol ν u x i j-spatialSymbol C x i j‖≤ η) ∧
      (∀ x i j,‖bareSymbol ν x i j-spatialSymbol D x i j‖≤ η) ∧
      ∀ {ℓ : ℝ} (ε : ℕ → ℝ) (m : ℕ → ℕ) [∀ n,NeZero (m n)] (h : ∀ n,0≤ ε n),
        Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ) →
        Tendsto m atTop atTop → ∀ l τ : ℝ,
        ∀ᶠ j in atTop,∀ᶠ n in atTop,∃ hs : 3*ε n< ν^4,
          let U := hartreeEnergyRoot n (m n) p oneSpring (h n) hs
          ‖signedContraction (periodicTwoTime ν u) (nativeFace U (l*ε n^2/τ))-
            (∫ X in (0:ℝ)..1,localContraction (spatialSymbol C)
              (finiteRecordSymbol D ν ℓ l τ j) X)‖≤ η :=
  local_polynomial_reduction p hu e
end

-- R6 (52) after removal of both spatial and face approximations.
section
open Filter Matrix PacketTopology
open scoped Topology
local notation "oneSpring" => (by norm_num : (0:ℝ)≤1)

example : Measure.map framePoint frameLaw =
    cellLaw.prod (waveHaar.prod (waveHaar.prod waveHaar)) := frame_point_law.map_eq

example : Measure.map (fun k : SlabWave => -k) waveLaw=waveLaw := reverse_wave_law.map_eq

example (ν ℓ l τ : ℝ) (x : PacketPoint) (i j : Bool) :
    physicalRecordSymbol ν ℓ l τ x i j =
      (if i then 1 else (bareFrequency ν x:ℂ))*faceMatrixEntry ν ℓ l τ i j x*
      (if j then 1 else (bareFrequency ν x:ℂ)) := by
  cases i <;> cases j <;>
    simp [physicalRecordSymbol,Matrix.mul_apply,bareSymbol]

example {ν u ℓ : ℝ} (p : 0< ν) (hu : 0≤ u)
    (ε : ℕ → ℝ) (m : ℕ → ℕ) [∀ n,NeZero (m n)] (he : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hm : Tendsto m atTop atTop) (l τ : ℝ) :
    Integrable (localContraction (lineSymbol ν u) (physicalRecordSymbol ν ℓ l τ)) cellLaw ∧
    ∀ η : ℝ,0< η → ∀ᶠ n in atTop,∃ hs : 3*ε n< ν^4,
      let U := hartreeEnergyRoot n (m n) p oneSpring (he n) hs
      let R := recordBracket (periodicTwoTime ν u) (nativeFace U (l*ε n^2/τ))
      let Q := R false false
      ‖(∑ z,(6*Q z^3*R true true z+18*Q z^2*R false true z*R true false z))/
          (slabVolume n (m n):ℂ)-
        (∫ X in (0:ℝ)..1,localContraction (lineSymbol ν u)
          (physicalRecordSymbol ν ℓ l τ) X)‖< η := by
  obtain ⟨g,h⟩ := local_record_limit p hu ε m he scale hm l τ
  refine ⟨g,fun η e => ?_⟩
  filter_upwards [h η e] with n hn
  obtain ⟨hs,r⟩ := hn
  refine ⟨hs,?_⟩
  dsimp only at r ⊢
  rw [signed_contraction_formula] at r
  exact r
end

-- R6 (53). Expand both slots, the three Haar measures, the
-- denominator and the sign in the physical formula.
section
open Filter PacketTopology
open scoped Topology
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
local notation "oneSpring" => (by norm_num : (0:ℝ)≤1)

example (k : FreeWaves) :
    closedWaves k=![k.1,k.2.1,k.2.2,-(k.1+(k.2.1+k.2.2))] ∧
    (∑ i,closedWaves k i)=0 := ⟨rfl,closed_wave_sum k⟩

example : Measure.map lastWave (waveLaw.prod (waveLaw.prod waveLaw))=waveLaw :=
  last_wave_law.map_eq

example (ν ℓ l τ X : ℝ) (k : SlabWave) (s : Bool) :
    faceImpactSymbol ν ℓ l τ (X,-k) s=faceImpactSymbol ν ℓ l τ (X,k) (!s) :=
  reverse_impact ν ℓ l τ (X,k) s

example {ν X : ℝ} (p : 0< ν) (h : X ∈ Ioo (0:ℝ) 1) (u ℓ l τ : ℝ) :
    localContraction (lineSymbol ν u) (physicalRecordSymbol ν ℓ l τ) X=
    (-3/32:ℂ)*∑ s : Fin 4 → Bool,
      ∫ k : FreeWaves,
        let x := fun i => (X,closedWaves k i)
        let ω := fun i => bareFrequency ν (x i)
        let Dp := ∑ i,(waveSign (s i):ℂ)*ω i*faceImpactSymbol ν ℓ l τ (x i) (s i)
        let Dm := ∑ i,(waveSign (s i):ℂ)*ω i*faceImpactSymbol ν ℓ l τ (x i) (!(s i))
        Complex.exp (-Complex.I*u*((∑ i,waveSign (s i)*ω i : ℝ):ℂ))*
          (Dp*Dm/(∏ i,(ω i:ℂ)^2)) ∂(waveLaw.prod (waveLaw.prod waveLaw)) := by
  rw [four_leg_formula p u ℓ l τ h]
  rfl

example {ν : ℝ} (p : 0< ν) (u ℓ l τ X : ℝ) :
    fourPhaseIntegral ν u ℓ l τ X=
    (-3/32:ℂ)*∑ s,∫ k,(Real.cos (u*wavePhase ν X k s):ℂ)*
      fourAmplitude ν ℓ l τ X k s ∂freeLaw :=
  phase_eq_cos p u ℓ l τ X

example {ν u ℓ : ℝ} (p : 0< ν) (hu : 0≤ u)
    (ε : ℕ → ℝ) (m : ℕ → ℕ) [∀ n,NeZero (m n)] (he : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hm : Tendsto m atTop atTop) (l τ : ℝ) :
    Integrable (fourCosIntegral ν u ℓ l τ) cellLaw ∧
    ∀ η : ℝ,0< η → ∀ᶠ n in atTop,∃ hs : 3*ε n< ν^4,
      let U := hartreeEnergyRoot n (m n) p oneSpring (he n) hs
      let R := recordBracket (periodicTwoTime ν u) (nativeFace U (l*ε n^2/τ))
      let Q := R false false
      ‖(∑ z,(6*Q z^3*R true true z+18*Q z^2*R false true z*R true false z))/
          (slabVolume n (m n):ℂ)-
        (∫ X in (0:ℝ)..1,fourCosIntegral ν u ℓ l τ X)‖< η := by
  obtain ⟨g,h⟩ := four_record_limit p hu ε m he scale hm l τ
  refine ⟨g,fun η e => ?_⟩
  filter_upwards [h η e] with n hn
  obtain ⟨hs,r⟩ := hn
  refine ⟨hs,?_⟩
  dsimp only at r ⊢
  rw [signed_contraction_formula] at r
  exact r
end

-- R6 between (53) and (54). Keep the position average inside the
-- time integral and expand the two-against-two momentum convention.
section
open Filter PacketTopology
open scoped Topology Real
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

example {ν : ℝ} (p : 0< ν) :
    ∃ C : ℝ,0< C ∧ ∀ ℓ : ℝ,0≤ℓ → ∀ l τ u : ℝ,0≤ u →
      ‖∫ X in (0:ℝ)..1,fourCosIntegral ν u ℓ l τ X‖≤
        C*((1+u)^(-(7/6):ℝ)+(1+u)^(-(7/3):ℝ)) :=
  averaged_four_decay p

example {ν ℓ : ℝ} (p : 0< ν) (h : 0≤ℓ) (l τ : ℝ) :
    IntegrableOn (fun u => ∫ X in (0:ℝ)..1,fourCosIntegral ν u ℓ l τ X) (Set.Ioi 0) :=
  averaged_time_integrable p h l τ

example {η : ℝ} (h : 0< η) (a : ℝ) :
    (∫ u in Set.Ioi (0:ℝ),(Real.exp (-η*u):ℂ)*(Real.cos (u*a):ℂ))=
      ((η/(η^2+a^2):ℝ):ℂ) := damped_cosine_integral h a

example : twoPairs.card=6 := by decide

example {ν : ℝ} (p : 0< ν) (k : FreeWaves) (s : FourSigns) (h : wavePhase ν 0 k s=0) :
    s ∈ twoPairs := by
  by_contra e
  exact unbalanced_phase_ne p e k h

example (ν ℓ l τ η : ℝ) :
    (∑ s ∈ twoPairs,broadenedTerm ν ℓ l τ η s)=
      6*broadenedTerm ν ℓ l τ η ![true,true,false,false] :=
  six_resonances ν ℓ l τ η

example {ν η : ℝ} (p : 0< ν) (h : 0< η) (ℓ l τ : ℝ) :
    Integrable (regularizedCollision ν ℓ l τ η) cellLaw :=
  (collision_width_formula p h ℓ l τ).1

example {ν ℓ : ℝ} (p : 0< ν) (h : 0≤ℓ) (l τ : ℝ) :
    Tendsto (fun η : ℝ => (-9*(π:ℂ)/16)*
      (∫ X in (0:ℝ)..1,∫ k : FreeWaves,
        let v := ![k.1,k.2.1,k.2.2,k.1+k.2.1-k.2.2]
        let s : Fin 4 → Bool := ![true,true,false,false]
        let ω := fun i => bareFrequency ν (0,v i)
        let Φ := ∑ i,waveSign (s i)*ω i
        let D := fun b => ∑ i,(waveSign (s i):ℂ)*ω i*faceImpactSymbol ν ℓ l τ (X,v i) b
        ((η/(π*(η^2+Φ^2)):ℝ):ℂ)*(D true*D false/(∏ i,(ω i:ℂ)^2))
          ∂(waveLaw.prod (waveLaw.prod waveLaw))))
      (𝓝[>] 0)
      (𝓝 (∫ u in Set.Ioi (0:ℝ),∫ X in (0:ℝ)..1,fourCosIntegral ν u ℓ l τ X)) :=
  resonance_time_limit p h l τ
end

open scoped Real
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

-- R6 before (54). Keep the time exponent, momentum constraint and Haar normalization visible.
example {ν : ℝ} (p : 0< ν) :
    ∃ C : ℝ,0< C ∧ ∀ a : SlabWave,∀ u : ℝ,0≤ u →
      ‖∫ z : SlabWave × SlabWave,(Real.cos (u*collisionPhase ν (a,z)):ℂ)
        ∂waveLaw.prod waveLaw‖≤ C*(1+u)^(-(7/6:ℝ)) :=
  fixed_cosine_decay p

example {ν : ℝ} (p : 0< ν) :
    ∃ K : ℝ,0≤ K ∧ ∀ η : ℝ,0< η → ∀ i : Fin 4,
      Measure.map (fun k : FreeWaves => ![k.1,k.2.1,k.2.2,k.1+k.2.1-k.2.2] i)
        ((waveLaw.prod (waveLaw.prod waveLaw)).withDensity (fun k =>
          let ω := fun w => bareFrequency ν (0,w)
          let Φ := ω k.1+ω k.2.1-ω k.2.2-ω (k.1+k.2.1-k.2.2)
          ENNReal.ofReal (η/(π*(η^2+Φ^2)))))≤ ENNReal.ofReal K • waveLaw := by
  have t := resonance_marginals p
  simp only [resonanceMeasure,freeLaw,poissonWidth,phase_four,collisionWaves] at t
  exact t

open Filter
open scoped Topology
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

-- R6 before (54). Weak limits use the original finite measures and all
-- approaches to zero from the right, with the same bound for every limit.
example {ν : ℝ} (p : 0< ν) (η : ℝ) :
    (finiteResonance ν p η : Measure FreeWaves)=
      freeLaw.withDensity (fun k =>
        ENNReal.ofReal (η/(π*(η^2+(collisionPhase ν k)^2)))) := rfl

example {ν : ℝ} (p : 0< ν) {L : Filter ℝ} [L.NeBot] (l : L≤𝓝[>] 0) :
    ∃ (F : Filter ℝ) (_ : F.NeBot),F≤ L ∧
      ∃ ρ : FiniteMeasure FreeWaves,Tendsto (finiteResonance ν p) F (𝓝 ρ) :=
  resonance_weak_compact p l

example {ν : ℝ} (p : 0< ν) :
    ∃ K : ℝ,0≤ K ∧ ∀ (L : Filter ℝ) [L.NeBot],L≤𝓝[>] 0 →
      ∀ ρ : FiniteMeasure FreeWaves,Tendsto (finiteResonance ν p) L (𝓝 ρ) →
        ∀ i : Fin 4,(ρ : Measure FreeWaves).map (fun k => collisionWaves k i)≤
          ENNReal.ofReal K • waveLaw :=
  weak_resonance_marginals p

example {ν : ℝ} (p : 0< ν) :
    (dispersionHessian ν 0).det=(ν⁻¹)^3 := dispersion_det_origin p

example {ν : ℝ} (p : 0< ν) {L : Filter ℝ} [L.NeBot] (l : L≤𝓝[>] 0)
    {ρ : FiniteMeasure FreeWaves} (t : Tendsto (finiteResonance ν p) L (𝓝 ρ)) :
    ∀ᵐ k ∂(ρ : Measure FreeWaves),∀ i : Fin 4,
      (Matrix.of fun a b : Fin 3 => fderiv ℝ (fderiv ℝ
        (fun z => bareFrequency ν (0,collisionWaves k i+torusAngles z))) 0
          (waveDirection a) (waveDirection b)).det≠0 :=
  weak_regular_legs p l t

example {ν : ℝ} (p : 0< ν) (k : FreeWaves) (i j : Fin 3) :
    fderiv ℝ (fderiv ℝ (fun z : WaveOffsets => collisionPhase ν
      (k.1+torusAngles z.1,k.2.1+torusAngles z.2.1,k.2.2+torusAngles z.2.2))) 0
      (waveDirection i,0,0) (0,waveDirection j,0)=
      -dispersionHessian ν (k.1+k.2.1-k.2.2) i j :=
  congrFun (congrFun (collision_mixed_block p k) i) j

example {ν : ℝ} (p : 0< ν) {L : Filter ℝ} [L.NeBot] (l : L≤𝓝[>] 0)
    {ρ : FiniteMeasure FreeWaves} (t : Tendsto (finiteResonance ν p) L (𝓝 ρ)) :
    ∀ᵐ k ∂(ρ : Measure FreeWaves),(collisionHessian ν k).IsSymm ∧
      3≤(collisionHessian ν k).rank :=
  weak_collision_rank p l t

-- R6 before (54). Check the full nine-dimensional phase, the six free
-- parameters, both local inverse identities and all three signed squares.
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

example {ν : ℝ} (p : 0< ν) (k : FreeWaves)
    (r : (dispersionHessian ν (k.1+k.2.1-k.2.2)).det≠0) :
    ∃ (E : ((Fin 6 → ℝ) × (Fin 3 → ℝ)) ≃L[ℝ] WaveOffsets) (d : Fin 3 → ℝ),
      (∀ i,d i≠0) ∧ ∀ y i,fderiv ℝ (fderiv ℝ (collisionChart ν k)) 0
        (E (0,y)) (E (0,Pi.single i 1))=y i*d i := by
  obtain ⟨E⟩ := collision_frame p k r
  exact ⟨E.coord,E.weight,E.nonzero,E.diagonal⟩

example {ν : ℝ} (p : 0< ν) (k : FreeWaves)
    (r : (dispersionHessian ν (k.1+k.2.1-k.2.2)).det≠0)
    (crit : fderiv ℝ (collisionChart ν k) 0=0) :
    let Φ := fun u : WaveOffsets => collisionPhase ν
      (k.1+torusAngles u.1,k.2.1+torusAngles u.2.1,k.2.2+torusAngles u.2.2)
    ∃ (T : ((Fin 6 → ℝ) × (Fin 3 → ℝ)) → WaveOffsets)
      (U : WaveOffsets → ((Fin 6 → ℝ) × (Fin 3 → ℝ)))
      (s : Fin 3 → ℝ) (c : (Fin 6 → ℝ) → ℝ),
      (∀ i,s i^2=1) ∧ T 0=0 ∧ U 0=0 ∧
      ContDiffAt ℝ ⊤ T 0 ∧ ContDiffAt ℝ ⊤ U 0 ∧ ContDiffAt ℝ ⊤ c 0 ∧
      (∀ᶠ x in 𝓝 0,U (T x)=x) ∧ (∀ᶠ u in 𝓝 0,T (U u)=u) ∧
      (∀ᶠ x in 𝓝 0,Φ (T x)=(∑ i,s i*(x.2 i)^2)+c x.1) ∧
      (∀ᶠ x in 𝓝 0,fderiv ℝ Φ (T x)=0 → x.2=0) := by
  obtain ⟨C⟩ := collision_morse_splitting p k r crit
  exact ⟨C.toOffset,C.fromOffset,C.signs,C.residual,C.sign_sq,C.to_zero,C.from_zero,
    C.to_smooth,C.from_smooth,C.residual_smooth,C.left,C.right,C.phase,C.critical⟩

example {ν : ℝ} (p : 0< ν) {L : Filter ℝ} [L.NeBot] (l : L≤𝓝[>] 0)
    {ρ : FiniteMeasure FreeWaves} (t : Tendsto (finiteResonance ν p) L (𝓝 ρ)) :
    ∀ᵐ k ∂(ρ : Measure FreeWaves),fderiv ℝ (collisionChart ν k) 0=0 →
      Nonempty (CollisionMorseChart ν k) := by
  filter_upwards [weak_regular_legs p l t] with k hk
  exact collision_morse_splitting p k (hk 3)

-- R6 before (54). Positive width, arbitrary residual and all sign patterns.
example {η r : ℝ} (h : 0< η) (hr : 0< r) (s : Fin 3 → ℝ) (hs : ∀ i,s i^2=1) (b : ℝ) :
    (∫⁻ y in Metric.ball (0:Fin 3 → ℝ) r,
      ENNReal.ofReal (η/(π*(η^2+((∑ i,s i*(y i)^2)+b)^2))))≤
      (ENNReal.ofReal (π- -π)*2)*ENNReal.ofReal r :=
  collision_square_width h hr s hs b

-- A fixed patch and a finite constant work simultaneously for all r and η.
open scoped ENNReal in
example {ν : ℝ} {k : FreeWaves} (C : CollisionMorseChart ν k) :
    ∃ U : Set WaveOffsets,IsOpen U ∧ 0 ∈ U ∧
      (∀ u ∈ U,fderiv ℝ (collisionChart ν k) u=0 → (C.fromOffset u).2=0) ∧
      ∃ K : ℝ≥0∞,K≠∞ ∧ ∀ r : ℝ,0< r → ∃ A : Set WaveOffsets,MeasurableSet A ∧
        (∀ u ∈ U,‖(C.fromOffset u).2‖< r → u ∈ A) ∧
        ∀ η : ℝ,0< η →
          (∫⁻ u in A,ENNReal.ofReal (η/(π*(η^2+collisionChart ν k u^2))))≤
            K*ENNReal.ofReal r :=
  collision_offset_tube C

-- Test the original three independent waves, with the fourth fixed by momentum.
example {ν : ℝ} (p : 0< ν) {L : Filter ℝ} [L.NeBot] (l : L≤𝓝[>] 0)
    {ρ : FiniteMeasure FreeWaves} (t : Tendsto (finiteResonance ν p) L (𝓝 ρ)) :
    (ρ : Measure FreeWaves) {k | fderiv ℝ (fun u : WaveOffsets =>
      collisionPhase ν (k.1+torusAngles u.1,k.2.1+torusAngles u.2.1,
        k.2.2+torusAngles u.2.2)) 0=0}=0 := by
  simpa [ae_iff,collisionChart] using weak_regular_collision p l t

-- R6 (54). Check the independent regular graph prescription, including
-- the nine Haar factors, the selected partial derivative and the zero slice.
section
open scoped ENNReal
example {ν : ℝ} (p : 0< ν) (k : FreeWaves) (C : RegularCollisionChart ν k)
    (K : Set FreeWaves) (b : IsCompact K) (s : K ⊆ graphWave k C.E '' C.e.source)
    (f : FreeWaves → ℝ) (c : Continuous f) (u : Function.support f ⊆ K)
    (v : ∀ w,f w ∈ Set.Icc (0:ℝ) 1) :
    (ENNReal.ofReal (2*π))^9 *
      (∫⁻ w,ENNReal.ofReal (f w) ∂(regularResonance ν p : Measure FreeWaves))=
    ∫⁻ z : (ℝ × ℝ) × RealTriple × RealTriple,ENNReal.ofReal
      (C.e.target.indicator (fun y =>
        f (shiftWaves k (C.E (C.e.symm y))) /
        |fderiv ℝ (collisionChart ν k ∘ C.E) (C.e.symm y) (1,0)|) (0,z)) :=
  (regular_resonance_coarea p).2 k C K b s f c u v
end

example {ν : ℝ} (p : 0< ν) :
    (∃! ρ : FiniteMeasure FreeWaves,IsRegularCoarea ν ρ) ∧
    Tendsto (finiteResonance ν p) (𝓝[>] 0) (𝓝 (regularResonance ν p)) :=
  ⟨⟨_,regular_resonance_coarea p,fun _ a =>
    regular_coarea_unique p a (regular_resonance_coarea p)⟩,tendsto_regular_resonance p⟩

-- Both original impact slots are integrable as a product on the regular surface.
example {ν : ℝ} (p : 0< ν) (ℓ l q X : ℝ) :
    Integrable (collisionAmplitude ν ℓ l q X) (regularResonance ν p : Measure FreeWaves) :=
  regular_amplitude_integrable p ℓ l q X

-- Expand the position average, the momentum constraint, the two signed
-- sums and the coefficient. The second sum has no complex conjugation.
example {ν ℓ : ℝ} (p : 0< ν) (h : 0≤ℓ) (l q : ℝ) :
    let w := fun k : FreeWaves => ![k.1,k.2.1,k.2.2,k.1+k.2.1-k.2.2]
    let D := fun X k s => ∑ i : Fin 4,(waveSign (collisionSigns i):ℂ)*
      bareFrequency ν (0,w k i)*faceImpactSymbol ν ℓ l q (X,w k i) s
    let Q := fun X => (9*(π:ℂ)/16)*(∫ k,D X k true*D X k false/
      (∏ i : Fin 4,(bareFrequency ν (0,w k i):ℂ)^2)
      ∂(regularResonance ν p : Measure FreeWaves))
    Integrable Q cellLaw ∧
      (∫ u in Set.Ioi (0:ℝ),∫ X in (0:ℝ)..1,fourCosIntegral ν u ℓ l q X)=
        -(∫ X in (0:ℝ)..1,Q X) :=
  first_collision_local_form p h l q

-- R5 (42) and R6 §5. Keep the order of limits, the two moving endpoints,
-- the physical length factor, and the single shared frequency explicit.
section
local notation "oneSpring" => (by norm_num : (0:ℝ)≤1)

example {ε : ℕ → ℝ} (t : Tendsto ε atTop (𝓝 0)) (C U : ℝ) :
    Tendsto (fun n : ℕ =>
      C*(1/(n:ℝ)+(U^(-(1/6):ℝ)+(U+U^2)*(ε n+Real.sqrt (1/((n:ℝ)+1)))+
        U/n*Real.log (2+n)))) atTop (𝓝 (C*U^(-(1/6):ℝ))) :=
  clock_window_error_limit t C U

example {ν α δ b ℓ : ℝ} (p : 0< ν) (hα : 0< α) (hb : δ≤ b) (hl : 0<ℓ)
    (ε : ℕ → ℝ) (m : ℕ → ℕ) [∀ n,NeZero (m n)] (he : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hm : Tendsto m atTop atTop) (U : ℝ) :
    Tendsto (fun n =>
      let z := α*ε n^2
      ((ε n^2*((n:ℝ)+1):ℝ):ℂ)*
        (∫ y in (z*(δ*n))..(z*(b*n)),((y*Real.exp (-y):ℝ):ℂ)*
          (∫ l,clockShort n (m n) p (he n) U (y/α) l ∂recordFrequency 1))) atTop
      (𝓝 ((ℓ:ℂ)*(∫ y in (α*δ*ℓ)..(α*b*ℓ),((y*Real.exp (-y):ℝ):ℂ)*
        (∫ l,(∫ u in Set.Ioc 0 U,averagedFour ν ℓ l (y/α) u) ∂recordFrequency 1)))) :=
  board_clock_window_limit p hα hb hl ε m he scale hm U

example {ν α δ b A ℓ : ℝ}
    (p : 0< ν) (hα : 0< α) (hd : 0< δ) (hb : δ≤ b) (ha : 0≤ A) (hl : 0<ℓ)
    (ε : ℕ → ℝ) (m : ℕ → ℕ) [∀ n,NeZero (m n)] (he : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ A*m n) :
    ∀ η : ℝ,0< η → ∀ᶠ n in atTop,∃ hs : 3*ε n< ν^4,
      let W := hartreeEnergyRoot n (m n) p oneSpring (he n) hs
      let c := hartreeProfile n (m n) p oneSpring (he n) hs
      ‖((ε n:ℂ)^2)*middleReading (α*ε n^2) (δ*n) (b*n) (referenceSimplex W c)-
        (ℓ:ℂ)*(∫ y in (α*δ*ℓ)..(α*b*ℓ),((y*Real.exp (-y):ℝ):ℂ)*
          (∫ l,-(∫ X in (0:ℝ)..1,regularCollisionForm ν p
            (fun w => faceImpactSymbol ν ℓ l (y/α) (X,w) true)
            (fun w => faceImpactSymbol ν ℓ l (y/α) (X,w) false)) ∂recordFrequency 1))‖< η :=
  reference_clock_average p hα hd hb ha hl ε m he scale aspect

end

-- R6 (45) and §5, including the closed overlap at coincident endpoints.
example {t d e : ℝ} (ht : 0< t) (hd : 0≤ d) (he : 0≤ e) :
    (∫ l,portPhase (l/t) d*portPhase (l/t) e ∂recordFrequency 1)=
      (t:ℂ)⁻¹*(∫ r in Set.Icc 0 t,(if d≤ t-r then (1:ℂ) else 0)*(if e≤ r then 1 else 0)) :=
  impact_overlap ht hd he

-- The R1 trace starts at zero and reads the bath sign with probability
-- 1-R. Only the normal mode is reflected in the returning term.
example {ν ℓ x : ℝ} (p : 0< ν) (h : x ∈ Set.Ioo (0:ℝ) ℓ) (w : SlabWave) :
    zeroCollisionStep ν ℓ x 0 w=0 :=
  zero_collision_initial p h w

example {ν ℓ k : ℝ} (p : 0< ν) (hl : 0<ℓ) (hk : Real.sin k≠0)
    (x r : ℝ) (y z : WaveCircle) :
    let d := limitingNormalMass ν y z
    let w := firstWall false k
    let D := ℓ*impactTime d (x/ℓ) false k 0
    zeroCollisionStep ν ℓ x r ((k:WaveCircle),y,z)=
      if D≤ r then (if w then (-1:ℂ) else 1)*((1-wallReflectivity d k)/2:ℝ)+
        (wallReflectivity d k:ℂ)*zeroCollisionStep ν ℓ (if w then ℓ else 0) (r-D)
          (-(k:WaveCircle),y,z)
      else 0 :=
  zero_collision_characteristic p hl hk x r y z

example {ℓ : ℝ} (hl : 0<ℓ) (ν X r : ℝ) (w : SlabWave) :
    zeroCollisionStep ν ℓ (ℓ*X) r (-w.1,w.2)=
      faceRead ν ℓ X w true (fun d => if d≤ r then 1 else 0) ∧
    zeroCollisionStep ν ℓ (ℓ*X) r w=
      faceRead ν ℓ X w false (fun d => if d≤ r then 1 else 0) :=
  step_slots hl ν X r w

example {ν ℓ t : ℝ} (p : 0< ν) (hl : 0<ℓ) (ht : 0< t) :
    let Q := fun r x => regularCollisionForm ν p
      (fun w => zeroCollisionStep ν ℓ x (t-r) (-w.1,w.2)) (zeroCollisionStep ν ℓ x r)
    (∀ r,IntervalIntegrable (Q r) volume 0 ℓ) ∧
      IntervalIntegrable (fun r => ∫ x in (0:ℝ)..ℓ,Q r x) volume 0 t :=
  step_integrals p hl ht

example {ν α a b : ℝ} (p : 0< ν) (hα : 0< α) (ha : 0< a) (hab : a≤ b) (ℓ : ℝ) :
    IntervalIntegrable (fun y => ((y*Real.exp (-y):ℝ):ℂ)*singleCollisionReading ν p ℓ (y/α))
      volume a b :=
  single_collision_window_integrable p hα ha hab ℓ

-- R6 (43) with the actual middle reading, two physical integration
-- intervals, normalized time and normal reversal displayed together.
section
local notation "oneSpring" => (by norm_num : (0:ℝ)≤1)

example {ν α δ b A ℓ : ℝ}
    (p : 0< ν) (hα : 0< α) (hd : 0< δ) (hb : δ≤ b) (ha : 0≤ A) (hl : 0<ℓ)
    (ε : ℕ → ℝ) (m : ℕ → ℕ) [∀ n,NeZero (m n)] (he : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ A*m n) :
    ∀ η : ℝ,0< η → ∀ᶠ n in atTop,∃ hs : 3*ε n< ν^4,
      let W := hartreeEnergyRoot n (m n) p oneSpring (he n) hs
      let c := hartreeProfile n (m n) p oneSpring (he n) hs
      let L := fun t : ℝ => -((t:ℂ)⁻¹)*(∫ r in (0:ℝ)..t,∫ x in (0:ℝ)..ℓ,
        regularCollisionForm ν p (fun w => zeroCollisionStep ν ℓ x (t-r) (-w.1,w.2))
          (zeroCollisionStep ν ℓ x r))
      ‖((ε n:ℂ)^2)*middleReading (α*ε n^2) (δ*n) (b*n) (referenceSimplex W c)-
        (∫ y in (α*δ*ℓ)..(α*b*ℓ),((y*Real.exp (-y):ℝ):ℂ)*L (y/α))‖< η :=
  reference_single_collision p hα hd hb ha hl ε m he scale aspect

end

section
open SlabHeat3D.PacketTopology
open scoped Real Topology SchwartzMap FourierTransform
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

-- R13 (111) with the original time scale, and (113) on both branches.
example {n M : ℕ} [NeZero M] (U : Matrix (Site n M) (Site n M) ℝ)
    (H : SlabCoord (Site n M) → SlabCoord (Site n M) → ℂ)
    (hn : 0< n) {B : ℝ} (hb : 0≤ B) (η : ℝ) (i j : SlabCoord (Site n M)) :
    bulkHessian U H B (η/n) i j=
      ∫ a in Set.Ioc (0:ℝ) B,portPhase η a*transportedHessian U H (n*a) i j :=
  bulk_entry_rescale U H hn hb η i j

example (ν B η : ℝ) (F : PacketPoint → ℂ) (X k : ℝ) (y z : WaveCircle) (s : Bool) :
    branchAmplitude (reflectedBulkSymbol ν B η F) (X,(k:WaveCircle),y,z) s=
      ∫ a in Set.Ioc (0:ℝ) B,portPhase η a*(
        let d := limitingNormalMass ν y z
        let j := endpointLeg d X s k a
        ((wallReflectivity d k ^ j : ℝ):ℂ)*branchAmplitude F (rayEndpoint d X a s k j y z) s) :=
  reflected_bulk_branch ν B η F X k y z s

example {ν ℓ : ℝ} (hν : 0< ν) {m : ℕ → ℕ} [∀ n,NeZero (m n)]
    {ε : ℕ → ℝ} (he : ∀ n,0≤ ε n) (hs : ∀ n,3*ε n< ν^4)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hm : Tendsto m atTop atTop)
    (H : ScalarPolynomialData) {B : ℝ} (hb : 0≤ B) (η : ℝ)
    {ι : Type*} [Fintype ι] (P : ι → SlabMode) :
    let f := reflectedBulkSymbol ν B η (oddSymbol (scalarPolynomial H.terms))
    let D := fun x i j => branchMatrix f x i j-slabSymbol P x i j
    Integrable (fun q => ∑ i,∑ j,‖D (framePoint q) i j‖^2) frameLaw ∧
      Tendsto (fun n => normalizedHSSq (fun i j =>
        bulkHessian (hartreeEnergyRoot n (m n) hν (by norm_num : (0:ℝ)≤1) (he n) (hs n))
          (oddTranslation H) B (η/n) i j-slabQuantize P i j))
        atTop (𝓝 (∫ q,∑ i,∑ j,‖D (framePoint q) i j‖^2 ∂frameLaw)) :=
  reflected_translation_hs hν he hs scale hm H hb η P

variable {ν ℓ X T : ℝ} (hν : 0< ν) {m : ℕ → ℕ} [∀ n,NeZero (m n)]
    {ε : ℕ → ℝ} (he : ∀ n,0≤ ε n) (hs : ∀ n,3*ε n< ν^4)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (p : ∀ n,Face (m n)) {y z : WaveCircle}
    (hy : Tendsto (fun n => gridAngle (p n).1) atTop (𝓝 y))
    (hz : Tendsto (fun n => gridAngle (p n).2) atTop (𝓝 z))
    (g : 𝓢(ℝ,ℂ)) (hg : HasCompactSupport (fun u : ℝ => (𝓕 g) u))
    (s : Bool) {k : ℝ} (hk : Real.sin k≠0)
    (hx : X ∈ Set.Ioo (0:ℝ) 1)
local notation "unitSpring" => (by norm_num : (0:ℝ)≤1)
local notation "U" => (fun n => hartreeEnergyRoot n (m n) hν unitSpring (he n) (hs n))
local notation "D" => limitingNormalMass ν y z
variable {t : ℕ → ℝ} (ht : Tendsto (fun n => t n/n) atTop (𝓝 T))
    (hf : ∀ᶠ n in atTop,0≤ t n) (j : ℕ)
    (gap : rayGap (limitingNormalMass ν y z) X T s k j ∈ Set.Ioo (0:ℝ) 1)
local notation "R" => (wallReflectivity D k)^j
include scale hy hz ht hf gap hx hg hk

example {a : ∀ n,Fin (n+1)}
    (ha : Tendsto (fun n : ℕ => ((a n).val:ℝ)/n) atTop (𝓝 X))
    (hn : (∫ x,‖g x‖^2)=1) (H : ScalarPolynomialData) :
    Tendsto (fun n => cLength (packetResidual
      (transportedHessian (U n) (oddTranslation H) (t n))
      (((R:ℝ):ℂ)*translationValue H (rayEndpoint D X T s k j y z) s)
      (slabPacket (wrappedWindow g n) ((a n,p n,s),(k:WaveCircle))))) atTop (𝓝 0) :=
  endpoint_frame_read hν he hs scale p hy hz g hg s hk hx ht hf j gap ha hn H

end

section
open Filter SlabHeat3D.PacketTopology
open scoped Real Topology SchwartzMap
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1200000
local notation "unitSpring" => (by norm_num : (0:ℝ)≤1)

-- Check (111) on the original harmonic transition, including the Wick factor.
example {n M : ℕ} [NeZero M] {ν ε : ℝ} (hν : 0< ν) (he : 0≤ ε) (hs : 3*ε< ν^4)
    (u : Fin (n+1) → ℂ) (f : C(PacketPoint,ℂ)) (B η : ℝ) (x : Phase n M) :
    let W := hartreeEnergyRoot n M hν unitSpring he hs
    (n:ℂ)⁻¹*(∫ t in Ioc (0:ℝ) (B*n),
      portPhase (η/n) t*harmonicTransition W t (packetTest W u f) x)=
      energyAppellTensor W (referenceGibbs W)
        (halfSlots (bulkHessian W (packetHessian u f) B (η/n))) x :=
  (packet_bulk_input hν unitSpring he hs u f B η x).2

-- Fixed comparison in (113), with both matrix indices, actual volume and time.
example {ν ℓ B : ℝ} (hν : 0< ν) {m : ℕ → ℕ} [∀ n,NeZero (m n)]
    {ε : ℕ → ℝ} (he : ∀ n,0≤ ε n) (hs : ∀ n,3*ε n< ν^4)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hm : Tendsto m atTop atTop) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (f : C(PacketPoint,ℂ)) (hf : MirrorOddSymbol f) (hb : 0≤ B) (η : ℝ)
    {ι : Type*} [Fintype ι] (P : ι → SlabMode) :
    Tendsto (fun n : ℕ =>
      let W := hartreeEnergyRoot n (m n) hν unitSpring (he n) (hs n)
      (∑ i,∑ j,‖(∫ t in Ioc (0:ℝ) (B*n),portPhase (η/n) t*
        ((n:ℂ)⁻¹*transportedHessian W (packetHessian (wrappedWindow g n) f) t i j))-
          slabQuantize P i j‖^2)/(((n:ℝ)+1)*(m n:ℝ)^2))
      atTop (𝓝 (∫ q,∑ i,∑ j,‖branchMatrix (reflectedBulkSymbol ν B η f) (framePoint q) i j-
        slabSymbol P (framePoint q) i j‖^2 ∂frameLaw)) :=
  (smooth_bulk_hs hν he hs scale hm g hg f hf hb η P).2

-- The two limits in (51) are ordered, with the original input held fixed.
example {ν ℓ B : ℝ} (hν : 0< ν) {m : ℕ → ℕ} [∀ n,NeZero (m n)]
    {ε : ℕ → ℝ} (he : ∀ n,0≤ ε n) (hs : ∀ n,3*ε n< ν^4)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hm : Tendsto m atTop atTop) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (f : C(PacketPoint,ℂ)) (hf : MirrorOddSymbol f) (hb : 0≤ B) (η : ℝ) :
    Tendsto (fun j => limsup (fun n =>
      hsDistance (bulkHessian (hartreeEnergyRoot n (m n) hν unitSpring (he n) (hs n))
        (packetHessian (wrappedWindow g n) f) B (η/n))
        (slabQuantize (bulkFejer ν B η f j))) atTop) atTop (𝓝 0) :=
  (smooth_bulk_approximation hν he hs scale hm g hg f hf hb η).2

-- No all-board Hartree smallness assumption, and no frequency or
-- order dependence in the operator bound.
example {ν ℓ L B : ℝ} (hν : 0< ν) (hl : 0≤ L) (hb : 0≤ B)
    (ε : ℕ → ℝ) (m : ℕ → ℕ) [∀ n,NeZero (m n)] (he : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ L*m n)
    (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1) (f : C(PacketPoint,ℂ)) (hf : MirrorOddSymbol f) :
    ∃ K : ℝ,(∀ᶠ n in atTop,∃ hs : 3*ε n< ν^4,∀ η : ℝ,
      ‖energyOp (bulkHessian (hartreeEnergyRoot n (m n) hν unitSpring (he n) hs)
        (packetHessian (wrappedWindow g n) f) B (η/n))‖≤ K) ∧
      ∀ η : ℝ,(∀ j,∀ᶠ n in atTop,
        ‖energyOp (slabQuantize (n:=n) (M:=m n) (bulkFejer ν B η f j))‖≤ K) ∧
        ∀ δ : ℝ,0< δ → ∀ᶠ j in atTop,∀ᶠ n in atTop,∃ hs : 3*ε n< ν^4,
          hsDistance (bulkHessian (hartreeEnergyRoot n (m n) hν unitSpring (he n) hs)
            (packetHessian (wrappedWindow g n) f) B (η/n)) (slabQuantize (bulkFejer ν B η f j))< δ := by
  obtain ⟨K,_,a,b⟩ := smooth_bulk_tail hν hl hb ε m he scale aspect g hg f hf
  exact ⟨K,a,fun η => ⟨(b η).2.1,(b η).2.2.2⟩⟩

end

section
open Filter SlabHeat3D.PacketTopology
open scoped Real Topology SchwartzMap FourierTransform
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000
local notation "unitSpring" => (by norm_num : (0:ℝ)≤1)

-- R13 after (113). Check the signed bilinear trace, volume and branch
-- against the original packet test at the physical frequency η/n.
example {ν ℓ : ℝ} (hν : 0< ν) {m : ℕ → ℕ} [∀ n,NeZero (m n)]
    {ε : ℕ → ℝ} (he : ∀ n,0≤ ε n) (hs : ∀ n,3*ε n< ν^4)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hl : 0<ℓ) (hm : Tendsto m atTop atTop)
    (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    {f : PacketPoint → ℂ} (c : Continuous f) (η : ℝ) :
    Tendsto (fun n =>
      let A := faceHessian (hartreeEnergyRoot n (m n) hν unitSpring (he n) (hs n)) (η/n)
      let H := packetHessian (wrappedWindow g n) f
      (1/2:ℂ)*(((1:ℝ)/(((n:ℝ)+1)*(m n:ℝ)^2)) •
        (∑ i,∑ j,((momentumSign i:ℂ)*(momentumSign j:ℂ)*A i j)*H i j))) atTop
      (𝓝 (∫ q,f (framePoint q)*faceRead ν ℓ (framePoint q).1 (framePoint q).2 false
        (portPhase (η/ℓ)) ∂frameLaw)) := by
  simp only [face_read_phase,Prod.mk.eta]
  exact source_trace_limit hν he hs scale hl hm g hg c η

-- Keep the Fourier weight explicit until it is constructed from ψ.
example {ν ℓ L B : ℝ} (hν : 0< ν) (hl : 0<ℓ) (hL : 0≤ L)
    (ε : ℕ → ℝ) (m : ℕ → ℕ) [∀ n,NeZero (m n)] (he : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ L*m n)
    (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1) {f : PacketPoint → ℂ} (c : Continuous f)
    {β ψ : ℝ → ℂ} (ib : Integrable β) (ip : IntegrableOn ψ (Ioc 0 (ℓ*B)))
    (fourierWeight : ∀ a : ℝ,0≤ a → (∫ η,β η*portPhase η a)=
      ∫ r in Ioc 0 (ℓ*B),ψ r*(if ℓ*a≤ r then 1 else 0))
    (δ : ℝ) (hd : 0< δ) :
    ∀ᶠ n in atTop,∃ hs : 3*ε n< ν^4,
      dist (∫ η,β η*reversedQuadraticTrace
        (faceHessian (hartreeEnergyRoot n (m n) hν unitSpring (he n) hs) (η/n))
        (packetHessian (wrappedWindow g n) f))
        (∫ r in Ioc 0 (ℓ*B),ψ r*(∫ q,f (framePoint q)*
          zeroCollisionStep ν ℓ (ℓ*(framePoint q).1) r (framePoint q).2 ∂frameLaw))< δ :=
  source_cumulative_tail hν hl hL ε m he scale aspect g hg c ib ip fourierWeight δ hd

end

section
open Filter SlabHeat3D.PacketTopology
open scoped ContDiff Real Topology SchwartzMap FourierTransform Interval
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000
local notation "unitSpring" => (by norm_num : (0:ℝ)≤1)

-- The density uses angular frequency and works beyond the cutoff as well.
example {ℓ B : ℝ} (hl : 0<ℓ) {ψ : ℝ → ℂ} (cp : ContDiff ℝ ∞ ψ)
    (sp : tsupport ψ ⊆ Ioo 0 (ℓ*B)) :
    ∃ β : 𝓢(ℝ,ℂ),∀ a : ℝ,0≤ a →
      (∫ η,β η*Complex.exp (((η*a:ℝ):ℂ)*Complex.I))=∫ r in (ℓ*a)..(ℓ*B),ψ r := by
  obtain ⟨β,w⟩ := source_weight_exists hl cp sp
  exact ⟨β,fun a ha => (w a ha).1⟩

-- R13 after (113), with the Gibbs law, physical volume and dX dk shown.
example {ν ℓ L B : ℝ} (hν : 0< ν) (hl : 0<ℓ) (hL : 0≤ L)
    (ε : ℕ → ℝ) (m : ℕ → ℕ) [∀ n,NeZero (m n)] (he : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ L*m n)
    (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1) {f : PacketPoint → ℂ} (c : Continuous f)
    {ψ : ℝ → ℂ} (cp : ContDiff ℝ ∞ ψ) (sp : tsupport ψ ⊆ Ioo 0 (ℓ*B))
    (δ : ℝ) (hd : 0< δ) :
    ∀ᶠ n in atTop,∃ hs : 3*ε n< ν^4,
      let V := hartreeEnergyRoot n (m n) hν unitSpring (he n) hs
      let Q := packetTest V (wrappedWindow g n) f
      dist (∫ t in Ioi 0,(∫ r in (ℓ*(t/n))..(ℓ*B),ψ r)*
        (((1:ℝ)/(((n:ℝ)+1)*(m n:ℝ)^2)) •
          (∫ x,harmonicTransition V t Q x*(sigma x.2:ℂ) ∂gibbs n (m n) ν 1 (ε n))))
        (∫ r in Ioc 0 (ℓ*B),ψ r*(∫ X in Ico (0:ℝ) 1,∫ k,f (X,k)*
          zeroCollisionStep ν ℓ (ℓ*X) r k ∂waveLaw))< δ := by
  have v := (harmonic_source_tail hν hl hL ε m he scale aspect g hg c cp sp).2 δ hd
  filter_upwards [v] with n h
  obtain ⟨hs,_,e⟩ := h
  simp only [harmonicSourcePair,reversed_source_even] at e
  exact ⟨hs,e⟩

-- R13 (112) on the left, with the actual path and the cumulative
-- source in R12 (106) at the microscopic endpoint n r / ℓ.
example {ν ℓ L B : ℝ} (hν : 0< ν) (hl : 0<ℓ) (hL : 0≤ L)
    (ε : ℕ → ℝ) (m : ℕ → ℕ) [∀ n,NeZero (m n)] (he : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ L*m n)
    (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1) {f : PacketPoint → ℂ} (c : Continuous f)
    {ψ : ℝ → ℂ} (cp : ContDiff ℝ ∞ ψ) (sp : tsupport ψ ⊆ Ioo 0 (ℓ*B))
    (δ : ℝ) (hd : 0< δ) :
    ∀ᶠ n in atTop,∃ hs : 3*ε n< ν^4,
      let V := hartreeEnergyRoot n (m n) hν unitSpring (he n) hs
      let Q := packetTest V (wrappedWindow g n) f
      let vol := (slabVolume n (m n):ℂ)
      let A := fun t => (∫ z : PreparedSample n (m n),(sigma z.1.2:ℂ)*
        Q (microPath ν 1 (ε n) 0 z t) ∂preparedLaw n (m n) ν 1 (ε n))/vol
      let D := fun r => (∫ x,(∫ t in Ioc 0 (n*r/ℓ),(trueSource ν 1 (ε n) t x:ℂ))*
        Q (momentumReverse x) ∂gibbs n (m n) ν 1 (ε n))/vol
      dist (∫ t in Ioi 0,sourceTimeTest ℓ B ψ (t/n)*
        (A t-harmonicSourcePair ν (ε n) V Q t))
        (∫ r in Ioc 0 (ℓ*B),ψ r*(D r-zeroCollisionPair ν ℓ r f))< δ := by
  have v := weak_source_left_tail hν hl hL ε m he scale aspect g hg c cp sp δ hd
  simp only [responseAtTest,sourceRead,oscillatorySource,portPhase,zero_mul,
    Complex.ofReal_zero,Complex.exp_zero,mul_one] at v
  exact v

end

section
open Filter SlabHeat3D.PacketTopology
open scoped Real Topology Interval
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000
variable {n M : ℕ} [NeZero M] {ν ε : ℝ} (hν : 0< ν) (he : 0≤ ε)
  (hs : 3*ε< ν^4) (hn : 0< n)
local notation "V" => hartreeEnergyRoot n M hν (zero_le_one : (0:ℝ)≤1) he hs
local notation "C" => hartreeProfile n M hν (zero_le_one : (0:ℝ)≤1) he hs
local notation "H" => harmonicTransition V
local notation "B" => hartreePerturbation C
local notation "Ph" => Phase n M

-- R13 (112). Check the sign of B and every labelled replacement.
example {d : ℕ} (a : Fin d → SlabCoord (Site n M)) (x : Ph) :
    let W := fun b : Fin d → SlabCoord (Site n M) => energyAppell V (referenceGibbs V) b
    generator ν 1 ε 0 (W a) x=
      (∑ h,∑ i,energyDriftMatrix V (a h) i*W (Function.update a h i) x)+
      ε*∑ j,(3*C j*x.1 j-x.1 j^3)*momentumD j (W a) x := by
  exact (wick_drift_split hν he hs (energy_appell_growth _ _ a) x).trans
    (congrArg (fun z => z+_) (wick_leg_action hν he hs a x))

-- Expand the two source reads and the final Gibbs bracket in both cases.
example {t : ℝ} (ht : 0≤ t) :
    let Q := (fun x : Ph => (sigma x.2:ℂ))
    let R := fun (f : Ph → ℂ) (r : ℝ) =>
      ∫ x,(trueSource ν 1 ε r x:ℂ)*f (momentumReverse x) ∂gibbs n M ν 1 ε
    (∫ z : PreparedSample n M,(sigma z.1.2:ℂ)*Q (microPath ν 1 ε 0 z t)
      ∂preparedLaw n M ν 1 ε)/(slabVolume n M:ℂ)-
    ((1/slabVolume n M):ℝ) •
      (∫ x,H t Q x*(sigma (momentumReverse x).2:ℂ) ∂gibbs n M ν 1 ε)=
    ((ε:ℂ)*(∫ s in 0..t,R (H (t-s) (B (H s Q))) 0)+
      (ε:ℂ)^2*∫ s in 0..t,∫ u in 0..t-s,R (B (H u (B (H s Q)))) (t-s-u))/
      (slabVolume n M:ℂ) := by
  exact physical_source_duhamel hν he hs hn (Q:=(fun x : Ph => (sigma x.2:ℂ))) (.inl rfl) ht

example (w : Fin (n+1) → ℂ) (g : PacketPoint → ℂ) {t : ℝ} (ht : 0≤ t) :
    let Q := packetTest V w g
    let R := fun (f : Ph → ℂ) (r : ℝ) =>
      ∫ x,(trueSource ν 1 ε r x:ℂ)*f (momentumReverse x) ∂gibbs n M ν 1 ε
    (∫ z : PreparedSample n M,(sigma z.1.2:ℂ)*Q (microPath ν 1 ε 0 z t)
      ∂preparedLaw n M ν 1 ε)/(slabVolume n M:ℂ)-
    ((1/slabVolume n M):ℝ) •
      (∫ x,H t Q x*(sigma (momentumReverse x).2:ℂ) ∂gibbs n M ν 1 ε)=
    ((ε:ℂ)*(∫ s in 0..t,R (H (t-s) (B (H s Q))) 0)+
      (ε:ℂ)^2*∫ s in 0..t,∫ u in 0..t-s,R (B (H u (B (H s Q)))) (t-s-u))/
      (slabVolume n M:ℂ) := by
  exact physical_source_duhamel hν he hs hn (Q:=packetTest V w g) (.inr ⟨w,g,rfl⟩) ht
end

section
open Filter SlabHeat3D.PacketTopology
open scoped Real Topology Interval ContDiff SchwartzMap
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1500000
variable {n M : ℕ} [NeZero M] {ν ε : ℝ} (hν : 0< ν) (he : 0≤ ε)
  (hs : 3*ε< ν^4) (hn : 0< n)
local notation "W" => hartreeEnergyRoot n M hν (zero_le_one : (0:ℝ)≤1) he hs
local notation "C" => hartreeProfile n M hν (zero_le_one : (0:ℝ)≤1) he hs
local notation "H" => harmonicTransition W
local notation "B" => hartreePerturbation C
local notation "Ph" => Phase n M

-- R13 (110)–(112). Expand F, D_F and S_eta on their original time domains.
example {ℓ L : ℝ} (hl : 0<ℓ) (hL : 0≤ L) {ψ : ℝ → ℂ}
    (cp : ContDiff ℝ ∞ ψ) (sp : tsupport ψ ⊆ Ioo 0 (ℓ*L))
    (u : Fin (n+1) → ℂ) (g : PacketPoint → ℂ) :
    ∃ b : 𝓢(ℝ,ℂ),(∀ a,0≤ a → (∫ η,b η*portPhase η a)=sourceTimeTest ℓ L ψ a) ∧
    let Q := packetTest W u g
    let F := fun (η : ℝ) (x : Ph) => (n:ℂ)⁻¹*∫ s in Ioc 0 (L*n),portPhase (η/n) s*H s Q x
    let D := fun (η : ℝ) (x : Ph) =>
      ∫ u in Ioc 0 (L*n),portPhase (η/n) u*B (H u (B (F η))) x
    let S := fun (η : ℝ) (x : Ph) =>
      ∫ v in Ioc 0 (L*n),(trueSource ν 1 ε v x:ℂ)*portPhase (η/n) v
    let r := fun η => b η*((ε:ℂ)*(∫ u in 0..L*n,portPhase (η/n) u*
      harmonicSourcePair ν ε W (B (F η)) u)+(ε:ℂ)^2*
        ((∫ x,S η x*D η (momentumReverse x) ∂gibbs n M ν 1 ε)/(slabVolume n M:ℂ)))
    Integrable r ∧ (∫ t in Ioi 0,sourceTimeTest ℓ L ψ (t/n)*
      (preparedSourcePair ν ε Q t-harmonicSourcePair ν ε W Q t))=(n:ℂ)*∫ η,r η := by
  obtain ⟨b,q⟩ := source_weight_exists hl cp sp
  have a := fun t p => (q t p).1
  refine ⟨b,a,?_⟩
  intro Q F
  have e : F=fun η => energyAppellTensor W (referenceGibbs W)
      (halfSlots (bulkHessian W (packetHessian u g) L (η/n))) :=
    funext fun η => funext fun x => (harmonic_bulk_input hν (zero_le_one : (0:ℝ)≤1) he hs (packetHessian u g) L η x).2
  rw [e]
  exact packet_source_frequency hν he hs hn hl hL cp sp b a u g

example (z : ℝ) {δ L : ℝ} (hd : 0< δ) (h : δ≤ L) {b : ℝ → ℂ} (ib : Integrable b)
    (inv : ∀ a,0≤ a → (∫ η,b η*portPhase η a)=
      ∫ r in δ..L,(((z*n)^2*r*Real.exp (-(z*n)*r)*max 0 (1-a/r):ℝ):ℂ)) :
    let Q := fun x : Ph => (sigma x.2:ℂ)
    let F := fun (η : ℝ) (x : Ph) => ∫ s in Ioi 0,portPhase (η/n) s*H s Q x
    let D := fun (η : ℝ) (x : Ph) =>
      ∫ u in Ioc 0 (L*n),portPhase (η/n) u*B (H u (B (F η))) x
    let S := fun (η : ℝ) (x : Ph) =>
      ∫ v in Ioc 0 (L*n),(trueSource ν 1 ε v x:ℂ)*portPhase (η/n) v
    let r := fun η => b η*((ε:ℂ)*(∫ u in 0..L*n,portPhase (η/n) u*
      harmonicSourcePair ν ε W (B (F η)) u)+(ε:ℂ)^2*
        ((∫ x,S η x*D η (momentumReverse x) ∂gibbs n M ν 1 ε)/(slabVolume n M:ℂ)))
    Integrable r ∧ (∫ t in Ioi 0,faceRecordClock n z δ L (t/n)*
      (preparedSourcePair ν ε Q t-harmonicSourcePair ν ε W Q t))=∫ η,r η := by
  have a (t : ℝ) (p : 0≤ t) : (∫ η,b η*portPhase η t)=faceRecordClock n z δ L t := by
    rw [inv t p,face_record_clock_tent n z hd h]
    rfl
  intro Q F
  have e : F=fun η => energyAppellTensor W (referenceGibbs W)
      (halfSlots (faceHessian W (η/n))) :=
    funext fun η => funext fun x => (harmonic_face_input hν (zero_le_one : (0:ℝ)≤1) he hs η x).2
  rw [e]
  exact face_source_frequency hν he hs hn z hd h ib a
end

section
open Filter
open scoped Real Topology Interval
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1500000

-- R11 (88). The choice of C precedes the slab and the frequency.
example {α δ L ℓ : ℝ} (ha : 0< α) (hd : 0< δ) (hl : δ≤ L)
    (ε : ℕ → ℝ) (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ)) :
    ∃ C : ℝ,0≤ C ∧ ∀ n : ℕ,
      let z := α*ε n^2
      let b := faceAngularDensity n z δ L
      Integrable b ∧ (∀ x,0≤ x → (∫ η,b η*portPhase η x)=
        ∫ h in δ..L,(((z*n)^2*h*Real.exp (-(z*n)*h)*max 0 (1-x/h):ℝ):ℂ)) ∧
        ∀ η,‖b η‖≤ C/(1+|η|)^3 := by
  obtain ⟨C,p,q⟩ := face_density_sequence ha hd hl ε scale
  refine ⟨C,p,fun n => ⟨(q n).1,?_,(q n).2.2⟩⟩
  intro x hx
  exact ((q n).2.1 x hx).trans (face_record_clock_tent n _ hd hl x)

example (n : ℕ) (z δ L η : ℝ) :
    faceAngularDensity n z δ L η=((2*π)⁻¹:ℝ) •
      (∫ x,portPhase (-η) x*((Real.smoothTransition (x+2):ℂ)*faceRecordClock n z δ L x)) :=
  face_angular_formula n z δ L η

variable {n M : ℕ} [NeZero M] {ν ε : ℝ} (hν : 0< ν) (he : 0≤ ε)
  (hs : 3*ε< ν^4) (hn : 0< n)
local notation "W" => hartreeEnergyRoot n M hν (zero_le_one : (0:ℝ)≤1) he hs
local notation "cH" => hartreeProfile n M hν (zero_le_one : (0:ℝ)≤1) he hs
local notation "H" => harmonicTransition W
local notation "B" => hartreePerturbation cH
local notation "Ph" => Phase n M

-- R1 and R13 after (112). Check both laws, M², N, the original
-- middle window in y, and the full face half-line without inversion premises.
example {z δ L : ℝ} (hz : 0< z) (hd : 0< δ) (hl : δ≤ L) :
    let Q := fun x : Ph => (sigma x.2:ℂ)
    let gap := fun t => ((sourceCorrelation n M ν 1 ε t:ℂ)-
      ∫ x,Q x*H t Q x ∂referenceGibbs W)/(((M:ℝ)^2:ℝ):ℂ)
    let F := fun (η : ℝ) (x : Ph) => ∫ s in Ioi 0,portPhase (η/n) s*H s Q x
    let D := fun (η : ℝ) (x : Ph) =>
      ∫ u in Ioc 0 (L*n),portPhase (η/n) u*B (H u (B (F η))) x
    let S := fun (η : ℝ) (x : Ph) =>
      ∫ v in Ioc 0 (L*n),(trueSource ν 1 ε v x:ℂ)*portPhase (η/n) v
    let r := fun η => faceAngularDensity n z δ L η*
      ((ε:ℂ)*(∫ u in 0..L*n,portPhase (η/n) u*harmonicSourcePair ν ε W (B (F η)) u)+
        (ε:ℂ)^2*((∫ x,S η x*D η (momentumReverse x) ∂gibbs n M ν 1 ε)/(slabVolume n M:ℂ)))
    Integrable r ∧
      (∫ y in z*δ*n..z*L*n,((y*Real.exp (-y):ℝ):ℂ)*
        ∫ t in 0..y/z,((1-z*t/y:ℝ):ℂ)*gap t)=((n:ℂ)+1)*∫ η,r η := by
  intro Q gap F
  have e : F=fun η => energyAppellTensor W (referenceGibbs W)
      (halfSlots (faceHessian W (η/n))) :=
    funext fun η => funext fun x =>
      (harmonic_face_input hν (zero_le_one : (0:ℝ)≤1) he hs η x).2
  have u (t y : ℝ) : z*t/y=t/(y/z) := by simp only [div_eq_mul_inv, mul_inv_rev,inv_inv]; ring
  rw [e,mul_assoc z δ,mul_assoc z L]
  simp_rw [u]
  exact face_middle_frequency hν he hs hn hz hd hl
end

section
open Filter
open scoped Topology SchwartzMap
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1500000

variable {n M : ℕ} [NeZero M] {ν ε : ℝ} (hν : 0< ν) (he : 0≤ ε)
  (hs : 3*ε< ν^4)
local notation "W" => hartreeEnergyRoot n M hν (zero_le_one : (0:ℝ)≤1) he hs
local notation "Ph" => Phase n M

-- R13 before (114). Differentiate the original time integral in physical momentum.
example (η : ℝ) (i : Site n M) :
    let F := fun x : Ph => ∫ s in Ioi 0,portPhase (η/n) s*
      harmonicTransition W s (fun y => (sigma y.2:ℂ)) x
    ‖∫ x : Ph,(x.1 i:ℂ)*fderiv ℝ F x (momentumDirection i) ∂referenceGibbs W‖≤
      (1/2*(1/ν)+1/(2*ν^2))*min 1 (|η|/n) := by
  intro F
  have e : F=energyAppellTensor W (referenceGibbs W) (halfSlots (faceHessian W (η/n))) :=
    funext fun x => (harmonic_face_input hν zero_le_one he hs η x).2
  rw [e]
  exact force_face_bound hν he hs η i

-- The packet constant is chosen before the slab, coupling, site and frequency.
example {ν L : ℝ} (hv : 0< ν) (hl : 0≤ L) (g : PacketPoint → ℂ) (cg : Continuous g)
    (w : 𝓢(ℝ,ℂ)) (hw : (∫ x,‖w x‖^2)=1) :
    ∃ D : ℝ,0≤ D ∧ ∀ᶠ k : ℕ in atTop,∀ (m : ℕ) [NeZero m] (e : ℝ)
      (pe : 0≤ e) (se : 3*e< ν^4) (i : Site k m) (η : ℝ),
      let U := hartreeEnergyRoot k m hv (zero_le_one : (0:ℝ)≤1) pe se
      let F := fun x => (k:ℂ)⁻¹*(∫ s in Ioc 0 (L*k),portPhase (η/k) s*
        harmonicTransition U s (packetTest U (wrappedWindow w k) g) x)
      ‖∫ x : Phase k m,(x.1 i:ℂ)*fderiv ℝ F x (momentumDirection i) ∂referenceGibbs U‖≤
        D*min 1 ((1+|η|)/k) := by
  obtain ⟨K,b⟩ := packet_symbol_bounded cg
  refine ⟨L*|K| *(1/ν)+(2+L)*(|K| *(1/ν)*(1/ν)),by positivity,?_⟩
  filter_upwards [wrapped_unit w hw,eventually_gt_atTop 0] with k u hk
  intro m _ e pe se i η U F
  have a : F=energyAppellTensor U (referenceGibbs U)
      (halfSlots (bulkHessian U (packetHessian (wrappedWindow w k) g) L (η/k))) :=
    funext fun x => (harmonic_bulk_input hv zero_le_one pe se _ L η x).2
  rw [a]
  exact force_packet_bound hv pe se hl (abs_nonneg K) u cg
    (fun x h => (b x h).trans (le_abs_self _)) hk η i

-- Both faces, both physical components, the original volume and time cutoff.
example (L : ℝ) :
    (∫ t in Ioc 0 (L*n), (∑ i : Site n M,
      ((∑ o : BathPort M,((hartreeState W W⁻¹ t (0,Pi.single (heatSite o) 1)).1 i)^2)+
       (∑ o : BathPort M,((hartreeState W W⁻¹ t (0,Pi.single (heatSite o) 1)).2 i)^2)))/
       (((n:ℝ)+1)*M^2))≤(1/ν^2+1)/2 := by
  have v : slabVolume n M=((n:ℝ)+1)*M^2 := by simp [slabVolume,area]
  rw [←v]
  exact (force_port_normalized hν he hs _).2

-- These limits concern the right side of (114) only.
example {α δ L ℓ : ℝ} (ha : 0< α) (hd : 0< δ) (hl : δ≤ L)
    (e : ℕ → ℝ) (p : ∀ k,0≤ e k)
    (s : Tendsto (fun k : ℕ => (k:ℝ)*e k^2) atTop (𝓝 ℓ)) (β : 𝓢(ℝ,ℂ)) :
    Tendsto (fun k : ℕ => ((k:ℝ)+1)*e k*(∫ η,‖faceAngularDensity k (α*e k^2) δ L η‖*
      (min 1 (|η|/k)+e k^2))) atTop (𝓝 0) ∧
    Tendsto (fun k : ℕ => (k:ℝ)*e k*(∫ η,‖β η‖*
      (min 1 ((1+|η|)/k)+e k^2))) atTop (𝓝 0) := by
  exact ⟨by simpa only [forceWeight,zero_add] using (force_face_average ha hd hl e p s).2,
    (force_packet_average e p s β).2⟩
end

section
open Filter
open scoped Real Topology Interval SchwartzMap ContDiff
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 2000000

variable {n M : ℕ} [NeZero M] {ν ε : ℝ} (hν : 0< ν) (he : 0≤ ε)
  (hs : 3*ε< ν^4) (hn : 0< n)
local notation "W" => hartreeEnergyRoot n M hν (zero_le_one : (0:ℝ)≤1) he hs
local notation "cH" => hartreeProfile n M hν (zero_le_one : (0:ℝ)≤1) he hs
local notation "H" => harmonicTransition W
local notation "B" => hartreePerturbation cH
local notation "Ph" => Phase n M
local notation "J" => SlabCoord (Site n M)

-- The R10 (84) estimate used in (114) has a constant fixed before
-- both energy rows, the coupling and the two slab dimensions.
example (p q : J → ℝ) :
    |(∫ x,(p ⬝ᵥ energyChart W x)*(q ⬝ᵥ energyChart W x) ∂gibbs n M ν 1 ε)-
      (∫ x,(p ⬝ᵥ energyChart W x)*(q ⬝ᵥ energyChart W x) ∂referenceGibbs W)|≤
      forceGapCost ν*ε^2*Real.sqrt (∑ a,p a^2)*Real.sqrt (∑ a,q a^2) := by
  have h := force_covariance_bound (n:=n) (M:=M) hν he hs p q
  rw [forceGap,←chart_read_pair hν he hs] at h
  simpa only [chart_read_value,legMass] using h

-- Both instances of (114) read the interacting preparation and the
-- unprojected first force. The original 1/V is inside the time norm.
example (L η : ℝ) :
    let Q := fun x : Ph => (sigma x.2:ℂ)
    let F := fun x => ∫ s in Ioi 0,portPhase (η/n) s*H s Q x
    (∫ t in Ioc 0 (L*n),‖((1/(((n:ℝ)+1)*M^2)):ℝ) •
      (∫ x,H t (B F) x*Q (momentumReverse x) ∂gibbs n M ν 1 ε)‖)≤
        forceIntegralCost ν (1/2) (1/2*(1/ν)+1/(2*ν^2))*(min 1 (|η|/n)+ε^2) := by
  intro Q F
  have e : F=energyAppellTensor W (referenceGibbs W) (halfSlots (faceHessian W (η/n))) :=
    funext fun x => (harmonic_face_input hν zero_le_one he hs η x).2
  rw [e]
  exact force_face_integral hν he hs hn L η

example {L K : ℝ} (hl : 0≤ L) (hk : 0≤ K)
    {u : Fin (n+1) → ℂ} (hu : cMass u=1) {g : PacketPoint → ℂ} (cg : Continuous g)
    (bg : ∀ x : PacketPoint,x.1 ∈ Icc (0:ℝ) 1 → ‖g x‖≤ K) (η : ℝ) :
    let F := fun x => (n:ℂ)⁻¹*(∫ s in Ioc 0 (L*n),portPhase (η/n) s*H s (packetTest W u g) x)
    (∫ t in Ioc 0 (L*n),‖((1/(((n:ℝ)+1)*M^2)):ℝ) •
      (∫ x,H t (B F) x*(sigma (momentumReverse x).2:ℂ) ∂gibbs n M ν 1 ε)‖)≤
        forceIntegralCost ν (L*K) (L*K*(1/ν)+(2+L)*(K*(1/ν)*(1/ν)))*
          (min 1 ((1+|η|)/n)+ε^2) := by
  intro F
  have e : F=energyAppellTensor W (referenceGibbs W)
      (halfSlots (bulkHessian W (packetHessian u g) L (η/n))) :=
    funext fun x => (harmonic_bulk_input hν zero_le_one he hs _ L η x).2
  rw [e]
  exact force_packet_integral hν he hs hn hl hk hu cg bg η
end

section
open Filter
open scoped Real Topology Interval SchwartzMap ContDiff
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 2000000

-- Expand the complete second return in both limits. In particular
-- there is no projection, no harmonic replacement of S, and no conjugation.
example {ν ℓ α δ L : ℝ} (hν : 0< ν) (hl : 0<ℓ) (ha : 0< α) (hd : 0< δ) (hL : δ≤ L)
    (ε : ℕ → ℝ) (m : ℕ → ℕ) [∀ n,NeZero (m n)] (he : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ)) :
    ∀ r : ℝ,0< r → ∀ᶠ n in atTop,∃ hs : 3*ε n< ν^4,
      let U := hartreeEnergyRoot n (m n) hν (zero_le_one : (0:ℝ)≤1) (he n) hs
      let B := hartreePerturbation (hartreeProfile n (m n) hν (zero_le_one : (0:ℝ)≤1) (he n) hs)
      let H := harmonicTransition U
      let z := α*ε n^2
      let Q := fun x : Phase n (m n) => (sigma x.2:ℂ)
      let F := fun (η : ℝ) x => ∫ s in Ioi 0,portPhase (η/n) s*H s Q x
      let D := fun η x => ∫ u in Ioc 0 (L*n),portPhase (η/n) u*B (H u (B (F η))) x
      let S := fun (η : ℝ) x => ∫ v in Ioc 0 (L*n),(trueSource ν 1 (ε n) v x:ℂ)*portPhase (η/n) v
      let d := fun η => faceAngularDensity n z δ L η*
        ((∫ x,S η x*D η (momentumReverse x) ∂gibbs n (m n) ν 1 (ε n))/(slabVolume n (m n):ℂ))
      Integrable d ∧ dist (middleReading z (δ*n) (L*n) (faceCorrelationGap U ν (ε n)))
        ((ε n:ℂ)^2*((n:ℂ)+1)*(∫ η,d η))< r := by
  intro r hr
  filter_upwards [face_second_return_tail hν hl ha hd hL ε m he scale r hr] with n h
  obtain ⟨hs,h⟩ := h
  refine ⟨hs,?_⟩
  intro U B H z Q F
  have e : F=fun η => energyAppellTensor U (referenceGibbs U) (halfSlots (faceHessian U (η/n))) :=
    funext fun η => funext fun x => (harmonic_face_input hν zero_le_one (he n) hs η x).2
  rw [e]
  exact h

example {ν ℓ L T : ℝ} (hν : 0< ν) (hl : 0<ℓ) (hL : 0≤ L) (ht : 0≤ T)
    (ε : ℕ → ℝ) (m : ℕ → ℕ) [∀ n,NeZero (m n)] (he : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ L*m n)
    (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1) {f : PacketPoint → ℂ} (c : Continuous f)
    {ψ : ℝ → ℂ} (cp : ContDiff ℝ ∞ ψ) (sp : tsupport ψ ⊆ Ioo 0 (ℓ*T)) :
    ∃ β : 𝓢(ℝ,ℂ),(∀ a,0≤ a → (∫ η,β η*portPhase η a)=sourceTimeTest ℓ T ψ a) ∧
      ∀ r : ℝ,0< r → ∀ᶠ n in atTop,∃ hs : 3*ε n< ν^4,
        let U := hartreeEnergyRoot n (m n) hν (zero_le_one : (0:ℝ)≤1) (he n) hs
        let B := hartreePerturbation (hartreeProfile n (m n) hν (zero_le_one : (0:ℝ)≤1) (he n) hs)
        let H := harmonicTransition U
        let Q := packetTest U (wrappedWindow g n) f
        let F := fun (η : ℝ) x => (n:ℂ)⁻¹*(∫ s in Ioc 0 (T*n),portPhase (η/n) s*H s Q x)
        let D := fun η x => ∫ u in Ioc 0 (T*n),portPhase (η/n) u*B (H u (B (F η))) x
        let S := fun (η : ℝ) x => ∫ v in Ioc 0 (T*n),(trueSource ν 1 (ε n) v x:ℂ)*portPhase (η/n) v
        let d := fun η => β η*((∫ x,S η x*D η (momentumReverse x)
          ∂gibbs n (m n) ν 1 (ε n))/(slabVolume n (m n):ℂ))
        Integrable d ∧ dist ((ε n:ℂ)^2*n*∫ η,d η)
          (∫ t in Ioc 0 (ℓ*T),ψ t*(responseAtTest ν (ε n) ℓ Q t-zeroCollisionPair ν ℓ t f))< r := by
  obtain ⟨β,inv,b⟩ := packet_second_return_tail hν hl hL ht ε m he scale aspect g hg c cp sp
  refine ⟨β,inv,?_⟩
  intro r hr
  filter_upwards [b r hr] with n h
  obtain ⟨hs,h⟩ := h
  refine ⟨hs,?_⟩
  intro U B H Q F
  have e : F=fun η => energyAppellTensor U (referenceGibbs U)
      (halfSlots (bulkHessian U (packetHessian (wrappedWindow g n) f) T (η/n))) :=
    funext fun η => funext fun x => (harmonic_bulk_input hν zero_le_one (he n) hs _ T η x).2
  rw [e]
  exact h
end

section
open Filter
open scoped Real Topology Interval SchwartzMap ContDiff
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
variable {n M : ℕ} [NeZero M] {ν ε : ℝ} (hν : 0< ν) (he : 0≤ ε) (hs : 3*ε< ν^4)
local notation "W" => hartreeEnergyRoot n M hν (zero_le_one : (0:ℝ)≤1) he hs
local notation "C" => hartreeProfile n M hν (zero_le_one : (0:ℝ)≤1) he hs
local notation "ρ" => referenceGibbs W

-- Which input was removed from the exact D_F, and against which tests?
example {A : SlabCoord (Site n M) → SlabCoord (Site n M) → ℂ}
    (sym : ∀ a b,A a b=A b a) (T ξ : ℝ) :
    let F := energyAppellTensor W ρ (halfSlots A)
    let d := fun i => ∫ x : Phase n M,(x.1 i:ℂ)*fderiv ℝ F x (momentumDirection i) ∂ρ
    let Q := fun x : Phase n M => ∑ i,(-3*d i)*((x.1 i^2-C i:ℝ):ℂ)
    let R := hartreePerturbation C F-Q
    let B := fun x => ∫ t in Ioc 0 T,portPhase ξ t*
      hartreePerturbation C (harmonicTransition W t R) x
    let Z := fun x : Phase n M => ∑ l,returnDiagonal W d T ξ l*((x.1 l^2-C l:ℝ):ℂ)
    IsHarmonicTwo W (hartreePerturbation C F) Q ∧
      (∃ K : ComplexSlots (SlabCoord (Site n M)) 2,Z=energyAppellTensor W ρ K) ∧
      ∀ L : ComplexSlots (SlabCoord (Site n M)) 2,
        duhamelForce W C T ξ F-B-Z ∈ orthogonalTests ρ (energyAppellTensor W ρ L) := by
  intro F d Q R B Z
  obtain ⟨p,a,_,b⟩ := return_separation hν he hs sym T ξ
  have q : Q=energyAppellTensor W ρ (halfSlots (returnInputMatrix W d)) :=
    funext fun x => (return_site_wick hν he hs _ x).symm
  have z : Z=energyAppellTensor W ρ (halfSlots (returnSiteMatrix W (returnDiagonal W d T ξ))) :=
    funext fun x => (return_site_wick hν he hs _ x).symm
  change IsHarmonicTwo W (hartreePerturbation C F) Q ∧
    IsHarmonicTwo W (duhamelForce W C T ξ F-returnClock W C T ξ (hartreePerturbation C F-Q)) Z
  rw [q,z]
  refine ⟨p,?_⟩
  rw [←sub_eq_of_eq_add a] at b
  exact b

-- The covariance starts in column l of the inverse physical stiffness.
example (d : Site n M → ℂ) {m T : ℝ} (hm : 0≤ m) (hd : ∀ i,‖d i‖≤ m)
    (ht : 0≤ T) (ξ : ℝ) (l : Site n M) :
    let K := physicalHartree n M hν (zero_le_one : (0:ℝ)≤1) he hs
    let H := fun i t => (hartreeState W W⁻¹ t (K⁻¹.col l,0)).1 i
    returnDiagonal W d T ξ l=(∫ t in Ioc 0 T,portPhase ξ t*
      (-9*∑ i,d i*((deriv (fun s => H i s^2) t:ℝ):ℂ))) ∧
      ‖returnDiagonal W d T ξ l‖≤ returnTimeCost ν*m*min T (1+|ξ| *T) := by
  refine ⟨?_,return_diagonal_bound hν he hs hm hd ht ξ l⟩
  simp only [returnDiagonal,return_rate_deriv hν he hs,returnPosition,
    physical_native_position_covariance hν zero_le_one he hs]

-- Keep the true source, momentum reversal and volume in both frequency limits.
example (L η : ℝ) (A : ℝ → SlabCoord (Site n M) → SlabCoord (Site n M) → ℂ)
    (b : ℝ → ℂ) :
    let F := energyAppellTensor W ρ (halfSlots (A η))
    let d := returnDiagonal W (forceDiagonal W F) (L*n) (η/n)
    returnContribution W ν ε L A b η=b η*((∫ x : Phase n M,
      oscillatorySource ν 1 ε (L*n) (η/n) x*
        (∑ l,d l*(((momentumReverse x).1 l^2-C l:ℝ):ℂ)) ∂gibbs n M ν 1 ε)/(slabVolume n M:ℂ)) := by
  simp only [returnContribution,returnRead,sourceRead,return_site_wick hν he hs]

end

section
open Filter
open scoped Real Topology Interval SchwartzMap ContDiff
example {ν ℓ α δ L : ℝ} (hν : 0< ν) (hl : 0<ℓ) (ha : 0< α) (hd : 0< δ) (hL : δ≤ L)
    (ε : ℕ → ℝ) (m : ℕ → ℕ) [∀ n,NeZero (m n)] (he : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ)) :
    ∀ r : ℝ,0< r → ∀ᶠ n in atTop,∃ hs : 3*ε n< ν^4,
      let U := hartreeEnergyRoot n (m n) hν (zero_le_one : (0:ℝ)≤1) (he n) hs
      let F := fun η x => ∫ s in Ioi 0,portPhase (η/n) s*
        harmonicTransition U s (fun y => (sigma y.2:ℂ)) x
      let a := fun η => faceAngularDensity n (α*ε n^2) δ L η*
        returnRead U ν (ε n) (L*n) (η/n) (forceDiagonal U (F η))
      Integrable a ∧ (∫ η,‖a η‖)< r := by
  intro r hr
  filter_upwards [face_quadratic_return_tail hν hl ha hd hL ε m he scale r hr] with n h
  obtain ⟨hs,h⟩ := h
  refine ⟨hs,?_⟩
  intro U F
  have eq : F=fun η => energyAppellTensor U (referenceGibbs U) (halfSlots (faceHessian U (η/n))) :=
    funext fun η => funext fun x => (harmonic_face_input hν zero_le_one (he n) hs η x).2
  rw [eq]
  exact h

example {ν ℓ B : ℝ} (hν : 0< ν) (hl : 0<ℓ) (hb : 0≤ B)
    (ε : ℕ → ℝ) (m : ℕ → ℕ) [∀ n,NeZero (m n)] (he : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1) {f : PacketPoint → ℂ} (c : Continuous f)
    (β : 𝓢(ℝ,ℂ)) :
    ∀ r : ℝ,0< r → ∀ᶠ n in atTop,∃ hs : 3*ε n< ν^4,
      let U := hartreeEnergyRoot n (m n) hν (zero_le_one : (0:ℝ)≤1) (he n) hs
      let Q := packetHessian (M:=m n) (wrappedWindow g n) f
      let F := fun η x => (n:ℂ)⁻¹*(∫ s in Ioc 0 (B*n),portPhase (η/n) s*
        harmonicTransition U s (fun y => wickTwo Q (energyChart U y)) x)
      let a := fun η => β η*returnRead U ν (ε n) (B*n) (η/n) (forceDiagonal U (F η))
      Integrable a ∧ (∫ η,‖a η‖)< r := by
  intro r hr
  filter_upwards [packet_quadratic_return_tail hν hl hb ε m he scale g hg c β r hr] with n h
  obtain ⟨hs,h⟩ := h
  refine ⟨hs,?_⟩
  intro U Q F
  have eq : F=fun η => energyAppellTensor U (referenceGibbs U) (halfSlots (bulkHessian U Q B (η/n))) :=
    funext fun η => funext fun x => (harmonic_bulk_input hν zero_le_one (he n) hs Q B η x).2
  rw [eq]
  exact h
end

section
open Filter
open scoped Real Topology Interval SchwartzMap ContDiff Matrix
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
variable {n M : ℕ} [NeZero M] {ν ε : ℝ} (hν : 0< ν) (he : 0≤ ε) (hs : 3*ε< ν^4)
local notation "W" => hartreeEnergyRoot n M hν (zero_le_one : (0:ℝ)≤1) he hs
local notation "C" => hartreeProfile n M hν (zero_le_one : (0:ℝ)≤1) he hs
local notation "ρ" => referenceGibbs W
local notation "J" => SlabCoord (Site n M)

-- Sum the input row first. The three contractions all retain H_il.
example (A : J → J → ℂ) (t : ℝ) (a b : J) :
    fourthOutput W A t a b = ∑ i : Site n M,∑ l : Site n M,
      let p := oneCoefficientFlow W t (energyTestRow W (siteTestRow i))
      let r := energyTestRow W (siteTestRow l)
      let y := fun v => ∑ j,(oneCoefficientFlow W t (Pi.single j 1) v:ℂ)*A (.inr i) j
      let h := (returnPosition W t i l:ℂ)
      let m := (qpLeg W t i l:ℂ)
      18*(m*h*h)*(r a*y b+y a*r b) +
        (36*(m*h*(∑ j,y j*(r j:ℂ)))+18*(y (.inr l)*h*h))*((r a:ℂ)*p b+(p a:ℂ)*r b) := by
  rw [fourth_output_blocks]
  simp only [return_position_value,return_kick_value,←coefficient_state_flow_duality,
    dotProduct_single,mul_one]
  rfl

-- The whole harmonic quadratic projection, including the diagonal return.
example {A : J → J → ℂ} (sym : ∀ a b,A a b=A b a) (T ξ : ℝ) :
    let F := energyAppellTensor W ρ (halfSlots A)
    let K := fun a b => ∫ u in Ioc 0 T,portPhase ξ u*fourthOutput W A u a b
    let z := returnDiagonal W (forceDiagonal W F) T ξ
    let Z := fun x : Phase n M => ∑ l,z l*((x.1 l^2-C l:ℝ):ℂ)
    IsHarmonicTwo W (duhamelForce W C T ξ F) (energyAppellTensor W ρ (halfSlots K)+Z) := by
  intro F K z Z
  have h := fourth_full_projection hν he hs sym T ξ
  rw [fullReturnHessian,fourth_wick_add] at h
  have eq : Z=fourthWick W (returnSiteMatrix W z) :=
    funext fun x => (return_site_wick hν he hs _ x).symm
  rw [eq]
  exact h

example (L η : ℝ) (A : ℝ → J → J → ℂ) (b : ℝ → ℂ) :
    let read := fun f : Phase n M → ℂ =>
      (∫ x,oscillatorySource ν 1 ε (L*n) (η/n) x*f (momentumReverse x) ∂gibbs n M ν 1 ε) /
        (slabVolume n M:ℂ)
    let K := fun a c => ∫ u in Ioc 0 (L*n),portPhase (η/n) u*fourthOutput W (A η) u a c
    fourthSourceError W ν ε L A b η=b η*
      (read (energyAppellTensor W ρ (halfSlots (fullReturnHessian W (A η) (L*n) (η/n)))) -
       read (energyAppellTensor W ρ (halfSlots K))) := by rfl

end

section
open Filter
open scoped Real Topology Interval SchwartzMap ContDiff
set_option backward.isDefEq.respectTransparency false
example {ν ℓ α δ L : ℝ} (hν : 0< ν) (hl : 0<ℓ) (ha : 0< α) (hd : 0< δ) (hL : δ≤ L)
    (ε : ℕ → ℝ) (m : ℕ → ℕ) [∀ n,NeZero (m n)] (he : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ)) :
    ∀ r : ℝ,0< r → ∀ᶠ n in atTop,∃ hs : 3*ε n< ν^4,
      let U := hartreeEnergyRoot n (m n) hν (zero_le_one : (0:ℝ)≤1) (he n) hs
      let F := fun η x => ∫ s in Ioi 0,portPhase (η/n) s*
        harmonicTransition U s (fun y => (sigma y.2:ℂ)) x
      let A := fun η => faceHessian U (η/n)
      let a := fourthSourceError U ν (ε n) L A (faceAngularDensity n (α*ε n^2) δ L)
      (∀ η,IsHarmonicTwo U
        (duhamelForce U (hartreeProfile n (m n) hν zero_le_one (he n) hs) (L*n) (η/n) (F η))
        (fourthWick U (fullReturnHessian U (A η) (L*n) (η/n)))) ∧
      Integrable a ∧ (∫ η,‖a η‖)< r := by
  intro r hr
  filter_upwards [face_fourth_reduction hν hl ha hd hL ε m he scale r hr] with n h
  obtain ⟨hs,h⟩ := h
  refine ⟨hs,?_⟩
  intro U F A a
  have eq : F=fun η => energyAppellTensor U (referenceGibbs U) (halfSlots (faceHessian U (η/n))) :=
    funext fun η => funext fun x => (harmonic_face_input hν zero_le_one (he n) hs η x).2
  rw [eq]
  exact h

example {ν ℓ B : ℝ} (hν : 0< ν) (hl : 0<ℓ) (hb : 0≤ B)
    (ε : ℕ → ℝ) (m : ℕ → ℕ) [∀ n,NeZero (m n)] (he : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1) {f : PacketPoint → ℂ} (c : Continuous f)
    (β : 𝓢(ℝ,ℂ)) :
    ∀ r : ℝ,0< r → ∀ᶠ n in atTop,∃ hs : 3*ε n< ν^4,
      let U := hartreeEnergyRoot n (m n) hν (zero_le_one : (0:ℝ)≤1) (he n) hs
      let Q := packetHessian (M:=m n) (wrappedWindow g n) f
      let F := fun η x => (n:ℂ)⁻¹*(∫ s in Ioc 0 (B*n),portPhase (η/n) s*
        harmonicTransition U s (fun y => wickTwo Q (energyChart U y)) x)
      let A := fun η => bulkHessian U Q B (η/n)
      let a := fourthSourceError U ν (ε n) B A β
      (∀ η,IsHarmonicTwo U
        (duhamelForce U (hartreeProfile n (m n) hν zero_le_one (he n) hs) (B*n) (η/n) (F η))
        (fourthWick U (fullReturnHessian U (A η) (B*n) (η/n)))) ∧
      Integrable a ∧ (∫ η,‖a η‖)< r := by
  intro r hr
  filter_upwards [packet_fourth_reduction hν hl hb ε m he scale g hg c β r hr] with n h
  obtain ⟨hs,h⟩ := h
  refine ⟨hs,?_⟩
  intro U Q F A a
  have eq : F=fun η => energyAppellTensor U (referenceGibbs U) (halfSlots (bulkHessian U Q B (η/n))) :=
    funext fun η => funext fun x => (harmonic_bulk_input hν zero_le_one (he n) hs Q B η x).2
  rw [eq]
  exact h

end

section
open Filter
open scoped Real Topology Interval SchwartzMap ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

-- Uniformity in both sizes, both complex tests, cutoff and phase.
example {ν B R K : ℝ} (hν : 0< ν) (hb : 0≤ B) (hr : 0≤ R) (k : 0≤ K) :
    ∃ E D : ℝ,0< E ∧ 3*E< ν^4 ∧ 0≤ D ∧
      ∀ (n M : ℕ) [NeZero M],(n:ℝ)≤ R*M →
      ∀ (ε : ℝ) (he : 0≤ ε),ε≤ E → ∀ (hs : 3*ε< ν^4)
        (A : SlabCoord (Site n M) → SlabCoord (Site n M) → ℂ),PairBound A K →
        let U := hartreeEnergyRoot n M hν zero_le_one he hs
        let F := fourthOutput U A
        (∀ t ∈ Icc (0:ℝ) (B*n),∀ x y,
          ‖cPair (F t) x y‖≤ D*(1+t)^(-((14:ℝ)/13))*cLength x*cLength y) ∧
        ∀ L : ℝ,0≤ L → ∀ ξ : ℝ,∀ x y,
          ‖cPair (fun i j => ∫ t in Ioc L (B*n),portPhase ξ t*F t i j) x y‖≤
            13*D*(1+L)^(-((1:ℝ)/13))*cLength x*cLength y :=
  return_crossing_window hν hb hr k

-- Both source pairings run to the original endpoint. Only the
-- integrated Hessian in the second pairing uses the short time.
example {n M : ℕ} [NeZero M] (U : Matrix (Site n M) (Site n M) ℝ)
    (ν ε B L r : ℝ) (A : ℝ → SlabCoord (Site n M) → SlabCoord (Site n M) → ℂ)
    (b : ℝ → ℂ) :
    ShortReturnApprox U ν ε B L A b r ↔
      let read := fun η (f : Phase n M → ℂ) => b η*
        ((∫ x,oscillatorySource ν 1 ε (B*n) (η/n) x*f (momentumReverse x) ∂gibbs n M ν 1 ε)/
          (slabVolume n M:ℂ))
      let full := fun η => read η (energyAppellTensor U (referenceGibbs U)
        (halfSlots (fullReturnHessian U (A η) (B*n) (η/n))))
      let short := fun η => read η (energyAppellTensor U (referenceGibbs U)
        (halfSlots (fun i j => ∫ t in Ioc 0 (min L (B*n)),
          portPhase (η/n) t*fourthOutput U (A η) t i j)))
      Integrable full ∧ Integrable short ∧ (∫ η,‖full η-short η‖)< r ∧
        ‖(∫ η,full η)-(∫ η,short η)‖< r := Iff.rfl

example {ν ℓ α δ L : ℝ} (hν : 0< ν) (hl : 0<ℓ) (ha : 0< α) (hd : 0< δ) (hL : δ≤ L)
    (ε : ℕ → ℝ) (m : ℕ → ℕ) [∀ n,NeZero (m n)] (he : ∀ n,0≤ ε n)
    {R : ℝ} (rp : 0≤ R) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ R*m n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ)) :
    ∀ r : ℝ,0< r → ∀ᶠ L₀ : ℝ in atTop,∀ᶠ n in atTop,∃ hs : 3*ε n< ν^4,
      let U := hartreeEnergyRoot n (m n) hν (zero_le_one : (0:ℝ)≤1) (he n) hs
      let F := fun η x => ∫ s in Ioi 0,portPhase (η/n) s*
        harmonicTransition U s (fun y => (sigma y.2:ℂ)) x
      let A := fun η => faceHessian U (η/n)
      (∀ η,IsHarmonicTwo U
        (duhamelForce U (hartreeProfile n (m n) hν zero_le_one (he n) hs) (L*n) (η/n) (F η))
        (fourthWick U (fullReturnHessian U (A η) (L*n) (η/n)))) ∧
      ShortReturnApprox U ν (ε n) L L₀ A (faceAngularDensity n (α*ε n^2) δ L) r := by
  intro r hr
  filter_upwards [face_short_return hν hl ha hd hL ε m he rp aspect scale r hr] with L₀ a
  filter_upwards [a] with n h
  obtain ⟨hs,h⟩ := h
  refine ⟨hs,?_⟩
  intro U F A
  have eq : F=fun η => energyAppellTensor U (referenceGibbs U) (halfSlots (faceHessian U (η/n))) :=
    funext fun η => funext fun x => (harmonic_face_input hν zero_le_one (he n) hs η x).2
  rw [eq]
  exact h

example {ν ℓ B : ℝ} (hν : 0< ν) (hl : 0<ℓ) (hb : 0≤ B)
    (ε : ℕ → ℝ) (m : ℕ → ℕ) [∀ n,NeZero (m n)] (he : ∀ n,0≤ ε n)
    {R : ℝ} (rp : 0≤ R) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ R*m n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1) {f : PacketPoint → ℂ} (c : Continuous f)
    (β : 𝓢(ℝ,ℂ)) :
    ∀ r : ℝ,0< r → ∀ᶠ L₀ : ℝ in atTop,∀ᶠ n in atTop,∃ hs : 3*ε n< ν^4,
      let U := hartreeEnergyRoot n (m n) hν (zero_le_one : (0:ℝ)≤1) (he n) hs
      let Q := packetHessian (M:=m n) (wrappedWindow g n) f
      let F := fun η x => (n:ℂ)⁻¹*(∫ s in Ioc 0 (B*n),portPhase (η/n) s*
        harmonicTransition U s (fun y => wickTwo Q (energyChart U y)) x)
      let A := fun η => bulkHessian U Q B (η/n)
      (∀ η,IsHarmonicTwo U
        (duhamelForce U (hartreeProfile n (m n) hν zero_le_one (he n) hs) (B*n) (η/n) (F η))
        (fourthWick U (fullReturnHessian U (A η) (B*n) (η/n)))) ∧
      ShortReturnApprox U ν (ε n) B L₀ A β r := by
  intro r hr
  filter_upwards [packet_short_return hν hl hb ε m he rp aspect scale g hg c β r hr] with L₀ a
  filter_upwards [a] with n h
  obtain ⟨hs,h⟩ := h
  refine ⟨hs,?_⟩
  intro U Q F A
  have eq : F=fun η => energyAppellTensor U (referenceGibbs U) (halfSlots (bulkHessian U Q B (η/n))) :=
    funext fun η => funext fun x => (harmonic_bulk_input hν zero_le_one (he n) hs Q B η x).2
  rw [eq]
  exact h

end

section
open Filter
open scoped Real Topology Interval SchwartzMap
set_option maxHeartbeats 800000

-- R9 §3, in the native chart before any periodic approximation.
example {n M : ℕ} [NeZero M] {ν ε : ℝ} (hν : 0< ν) (he : 0≤ ε) (s : 3*ε< ν^4)
    (A : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℂ) (t : ℝ) :
    let H := hartreeEnergyRoot n M hν zero_le_one he s
    let D := complexChart H
    let X := nativeTwoTime H (physicalHartree n M hν zero_le_one he s)⁻¹
    fourthOutput H A t=returnProducts (fun i => (X t*D) (.inl i))
      (fun i => (X 0*D) (.inl i)) (fun i => (A*(D*(X t*D))) (.inr i)) :=
  short_native_board hν he s A t

-- R13 (115). Check the two errors separately with the full physical clock,
-- the volume in each norm, the native Wick map and the original time reversal.
example {ν ℓ B L : ℝ} (hν : 0< ν) {m : ℕ → ℕ} [∀ n,NeZero (m n)]
    {ε : ℕ → ℝ} (he : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hm : Tendsto m atTop atTop) (hl : 0<ℓ) (hb : 0≤ B) (p : 0≤ L) (η : ℝ)
    (r : ℝ) (rp : 0< r) :
    ∀ᶠ j in atTop,∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,
      let H := hartreeEnergyRoot n (m n) hν zero_le_one (he n) s
      let A := faceHessian H (η/n)
      let D : Matrix (SlabCoord (Site n (m n))) (SlabCoord (Site n (m n))) ℂ :=
        slabQuantize (faceFejer ν ℓ η ℓ j)
      let X := fun a b => ∫ t in Ioc 0 (min L (B*n)),portPhase (η/n) t*fourthOutput H A t a b
      let Y := fun a b => ∫ t in Ioc 0 (min L (B*n)),periodicOutput ν D t a b
      let V := ((n:ℝ)+1)*area (m n)
      let S := oscillatorySource ν 1 (ε n) (B*n) (η/n)
      let μ := gibbs n (m n) ν 1 (ε n)
      Real.sqrt ((∑ a,∑ b,‖X a b-Y a b‖^2)/V)< r ∧
      ‖(∫ x,S x*cutReturn H A (min L (B*n)) 0 (η/n) (momentumReverse x) ∂μ)/(V:ℂ)-
        (∫ x,S x*fourthWick H Y (momentumReverse x) ∂μ)/(V:ℂ)‖< r := by
  filter_upwards [face_periodic_return hν he scale hm hl hb p η r rp] with j q
  filter_upwards [q] with n h
  obtain ⟨s,u⟩ := h
  exact ⟨s,max_lt_iff.mp u⟩

example {ν ℓ B L : ℝ} (hν : 0< ν) {m : ℕ → ℕ} [∀ n,NeZero (m n)]
    {ε : ℕ → ℝ} (he : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hm : Tendsto m atTop atTop) (hb : 0≤ B) (p : 0≤ L) (η : ℝ)
    (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1) (f : C(PacketPoint,ℂ)) (hf : MirrorOddSymbol f)
    (r : ℝ) (rp : 0< r) :
    ∀ᶠ j in atTop,∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,
      let H := hartreeEnergyRoot n (m n) hν zero_le_one (he n) s
      let A := bulkHessian H (packetHessian (wrappedWindow g n) f) B (η/n)
      let D : Matrix (SlabCoord (Site n (m n))) (SlabCoord (Site n (m n))) ℂ :=
        slabQuantize (bulkFejer ν B η f j)
      let X := fun a b => ∫ t in Ioc 0 (min L (B*n)),portPhase (η/n) t*fourthOutput H A t a b
      let Y := fun a b => ∫ t in Ioc 0 (min L (B*n)),periodicOutput ν D t a b
      let V := ((n:ℝ)+1)*area (m n)
      let S := oscillatorySource ν 1 (ε n) (B*n) (η/n)
      let μ := gibbs n (m n) ν 1 (ε n)
      Real.sqrt ((∑ a,∑ b,‖X a b-Y a b‖^2)/V)< r ∧
      ‖(∫ x,S x*cutReturn H A (min L (B*n)) 0 (η/n) (momentumReverse x) ∂μ)/(V:ℂ)-
        (∫ x,S x*fourthWick H Y (momentumReverse x) ∂μ)/(V:ℂ)‖< r := by
  filter_upwards [packet_periodic_return hν he scale hm hb p η g hg f hf r rp] with j q
  filter_upwards [q] with n h
  obtain ⟨s,u⟩ := h
  exact ⟨s,max_lt_iff.mp u⟩

end

section
open Filter
open scoped Real Topology Interval SchwartzMap ComplexConjugate
set_option maxHeartbeats 800000

-- The quantified approximations exist at every positive accuracy,
-- even when the physical time window has zero length.
example {ν B L δ : ℝ} (hν : 0< ν) (hb : 0≤ B) (hl : 0≤ L) (d : 0< δ) :
    ∃ (ι : Type) (_ : Fintype ι) (D Z : SpatialPolynomial)
      (X : ι → SpatialPolynomial) (w : ι → ℝ → ℝ),
      ShiftRule ν (if B=0 then 0 else L) δ D Z X w :=
  shift_rule_exists hν (shift_span_eventually hb hl).1 d

-- Wrapped displacement coincidences are retained at each finite size.
example {m : ℕ → ℕ} [∀ n,NeZero (m n)] (hm : Tendsto m atTop atTop)
    (s t : RowTerm) (n : ℕ) (a b : Site n (m n)) :
    rowEntry (matchedRow hm s t) a b=rowEntry s a b*rowEntry t a b ∧
    (matchedRow hm s t).limit=(if s.step=t.step then s.limit*t.limit else 0) :=
  ⟨matched_entry hm s t n a b,rfl⟩

-- At fixed slow position the convolution uses the full reversed difference.
example {m : ℕ → ℕ} [∀ n,NeZero (m n)] (hm : Tendsto m atTop atTop)
    (s t : RowTerm) (X : ℝ) (k : SlabWave) :
    (∫ q,rowSymbol s (X,q)*rowSymbol t (X,k-q) ∂waveLaw)=
      rowSymbol (matchedRow hm s t) (X,k) :=
  matched_symbol_term hm s t (X,k)

-- R13 (115), face input. The polynomial is fixed before the size limit.
example {ν ℓ B L : ℝ} (hν : 0< ν) {m : ℕ → ℕ} [∀ n,NeZero (m n)]
    {ε : ℕ → ℝ} (he : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hm : Tendsto m atTop atTop) (hl : 0<ℓ) (hb : 0≤ B) (p : 0≤ L) (η : ℝ)
    (r : ℝ) (rp : 0< r) :
    ∀ᶠ j in atTop,∀ᶠ δ in 𝓝[>] (0:ℝ),
      ∀ {ι : Type} [Fintype ι] {D Z : SpatialPolynomial}
        {X : ι → SpatialPolynomial} {w : ι → ℝ → ℝ},
        ShiftRule ν (if B=0 then 0 else L) δ D Z X w →
        ∃ (κ : Type) (_ : Fintype κ) (Q : κ → SlabMode),
          (∀ x a b,slabSymbol Q x a b=
            ∑ i,(∫ t in Ioc 0 (if B=0 then 0 else L),(w i t:ℂ))*
              shiftOutputSymbol D (X i) Z
                (fun z => slabSymbol (faceFejer ν ℓ η ℓ j) z) x a b) ∧
          ∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,
            let U := hartreeEnergyRoot n (m n) hν zero_le_one (he n) s
            let A := faceHessian U (η/n)
            let H := fun a b => ∫ t in Ioc 0 (min L (B*n)),portPhase (η/n) t*fourthOutput U A t a b
            let V := ((n:ℝ)+1)*area (m n)
            let S := oscillatorySource ν 1 (ε n) (B*n) (η/n)
            let μ := gibbs n (m n) ν 1 (ε n)
            Real.sqrt ((∑ a,∑ b,‖H a b-slabQuantize Q a b‖^2)/V)< r ∧
            ‖(∫ x,S x*fourthWick U H (momentumReverse x) ∂μ)/(V:ℂ)-
              (∫ x,S x*fourthWick U (slabQuantize Q) (momentumReverse x) ∂μ)/(V:ℂ)‖< r := by
  have h := face_frozen_return hν he scale hm hl hb p η
  unfold FrozenReturn at h
  filter_upwards [h r rp] with j a
  filter_upwards [a] with δ b
  intro ι fi D Z X w rule
  obtain ⟨κ,fk,Q,s,_,g₀⟩ := b rule
  exact ⟨κ,fk,Q,s,g₀⟩

-- R13 (115), reflected smooth input. The polynomial is fixed before the size limit.
example {ν ℓ B L : ℝ} (hν : 0< ν) {m : ℕ → ℕ} [∀ n,NeZero (m n)]
    {ε : ℕ → ℝ} (he : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hm : Tendsto m atTop atTop) (hb : 0≤ B) (p : 0≤ L) (η : ℝ)
    (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1) (f : C(PacketPoint,ℂ)) (hf : MirrorOddSymbol f)
    (r : ℝ) (rp : 0< r) :
    ∀ᶠ j in atTop,∀ᶠ δ in 𝓝[>] (0:ℝ),
      ∀ {ι : Type} [Fintype ι] {D Z : SpatialPolynomial}
        {X : ι → SpatialPolynomial} {w : ι → ℝ → ℝ},
        ShiftRule ν (if B=0 then 0 else L) δ D Z X w →
        ∃ (κ : Type) (_ : Fintype κ) (Q : κ → SlabMode),
          (∀ x a b,slabSymbol Q x a b=
            ∑ i,(∫ t in Ioc 0 (if B=0 then 0 else L),(w i t:ℂ))*
              shiftOutputSymbol D (X i) Z
                (fun z => slabSymbol (bulkFejer ν B η f j) z) x a b) ∧
          ∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,
            let U := hartreeEnergyRoot n (m n) hν zero_le_one (he n) s
            let A := bulkHessian U (packetHessian (wrappedWindow g n) f) B (η/n)
            let H := fun a b => ∫ t in Ioc 0 (min L (B*n)),portPhase (η/n) t*fourthOutput U A t a b
            let V := ((n:ℝ)+1)*area (m n)
            let S := oscillatorySource ν 1 (ε n) (B*n) (η/n)
            let μ := gibbs n (m n) ν 1 (ε n)
            Real.sqrt ((∑ a,∑ b,‖H a b-slabQuantize Q a b‖^2)/V)< r ∧
            ‖(∫ x,S x*fourthWick U H (momentumReverse x) ∂μ)/(V:ℂ)-
              (∫ x,S x*fourthWick U (slabQuantize Q) (momentumReverse x) ∂μ)/(V:ℂ)‖< r := by
  have h := packet_frozen_return hν he scale hm hb p η g hg f hf
  unfold FrozenReturn at h
  filter_upwards [h r rp] with j a
  filter_upwards [a] with δ b
  intro ι fi D Z X w rule
  obtain ⟨κ,fk,Q,s,_,g₀⟩ := b rule
  exact ⟨κ,fk,Q,s,g₀⟩

end

section
open Filter
open scoped Real Topology Interval SchwartzMap ComplexConjugate
set_option maxHeartbeats 800000

-- Per site, with both contractions retained on the finite board.
example {n M : ℕ} [NeZero M] (A B : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℂ) :
    (∫ z : EuclideanSpace ℝ (SlabCoord (Site n M)),
      wickTwo A (fun i => z i)*wickTwo B (fun i => z i) ∂energyNormal (SlabCoord (Site n M)))/
        ((((n:ℝ)+1)*area M:ℝ):ℂ)=(1/4:ℂ)*(perSiteTrace (A*B)+perSiteTrace (A*Bᵀ)) :=
  normal_wick_trace A B

example (ν : ℝ) (f : PacketPoint → Matrix Bool Bool ℂ) (t : ℝ) (x : PacketPoint) :
    barePolarRead (bareOutputSymbol ν f t) false x=
      bareDiagonal ν f t (x.1,-x.2.1,-x.2.2.1,-x.2.2.2) :=
  bare_diagonal_negative ν f t x

example {ν : ℝ} (hν : 0< ν) {f : PacketPoint → Matrix Bool Bool ℂ}
    (hf : ∀ i j,Continuous (fun x => f x i j)) (t X : ℝ)
    {h : PacketPoint → ℂ} (c : Continuous h) :
    (1/2:ℂ)*(∫ k : SlabWave,(∑ i,∑ j,branchMatrix h (X,k) i j*
      bareOutputSymbol ν f t (X,k) j i) ∂waveLaw)=
        ∫ k,h (X,k)*bareDiagonal ν f t (X,k) ∂waveLaw :=
  bare_diagonal_trace hν hf t X c

-- R13 (115), face input. The polynomial is fixed before the size limit.
example {ν ℓ B L : ℝ} (hν : 0< ν) {m : ℕ → ℕ} [∀ n,NeZero (m n)]
    {ε : ℕ → ℝ} (he : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hm : Tendsto m atTop atTop) (hl : 0<ℓ) (hb : 0≤ B) (p : 0≤ L) (η : ℝ)
    (r : ℝ) (rp : 0< r) :
    ∀ᶠ j in atTop,∀ τ : ℝ,0< τ →
      ∃ (κ : Type) (_ : Fintype κ) (Q : κ → SlabMode),
        (∀ x : PacketPoint,x.1 ∈ Icc (0:ℝ) 1 → ∀ i k,
          ‖bareIntegralSymbol ν (if B=0 then 0 else L) (fun z => slabSymbol (faceFejer ν ℓ η ℓ j) z) x i k-
            slabSymbol Q x i k‖< τ) ∧
        (∀ {ι : Type} [Fintype ι] (T : ι → ScalarMode) (X : ℝ),X ∈ Icc (0:ℝ) 1 →
          ∀ᶠ n in atTop,
            ‖normalWickPair (n:=n) (M:=m n) (fixedBoard (branchPolynomial T) X) (fixedBoard Q X)-
              (∫ k : SlabWave,scalarPolynomial T (X,k)*
                (∫ t in Ioc 0 (if B=0 then 0 else L),
                  bareDiagonal ν (fun z => slabSymbol (faceFejer ν ℓ η ℓ j) z) t (X,k)) ∂waveLaw)‖<
              τ+(∫ k : SlabWave,‖scalarPolynomial T (X,k)‖ ∂waveLaw)*(4*τ)) ∧
        ∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,
          let U := hartreeEnergyRoot n (m n) hν zero_le_one (he n) s
          let A := faceHessian U (η/n)
          let H := fun a b => ∫ t in Ioc 0 (min L (B*n)),portPhase (η/n) t*fourthOutput U A t a b
          let V := ((n:ℝ)+1)*area (m n)
          let S := oscillatorySource ν 1 (ε n) (B*n) (η/n)
          let μ := gibbs n (m n) ν 1 (ε n)
          Real.sqrt ((∑ a,∑ b,‖H a b-slabQuantize Q a b‖^2)/V)< r ∧
          ‖(∫ x,S x*fourthWick U H (momentumReverse x) ∂μ)/(V:ℂ)-
            (∫ x,S x*fourthWick U (slabQuantize Q) (momentumReverse x) ∂μ)/(V:ℂ)‖< r := by
  have h := face_bare_return hν he scale hm hl hb p η
  unfold BareReturn at h
  filter_upwards [h r rp] with j u
  intro τ tp
  obtain ⟨κ,fk,Q,_,_,gap,read,actual⟩ := u τ tp
  exact ⟨κ,fk,Q,gap,read,actual⟩

-- R13 (115), reflected smooth input. The polynomial is fixed before the size limit.
example {ν ℓ B L : ℝ} (hν : 0< ν) {m : ℕ → ℕ} [∀ n,NeZero (m n)]
    {ε : ℕ → ℝ} (he : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hm : Tendsto m atTop atTop) (hb : 0≤ B) (p : 0≤ L) (η : ℝ)
    (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1) (f : C(PacketPoint,ℂ)) (hf : MirrorOddSymbol f)
    (r : ℝ) (rp : 0< r) :
    ∀ᶠ j in atTop,∀ τ : ℝ,0< τ →
      ∃ (κ : Type) (_ : Fintype κ) (Q : κ → SlabMode),
        (∀ x : PacketPoint,x.1 ∈ Icc (0:ℝ) 1 → ∀ i k,
          ‖bareIntegralSymbol ν (if B=0 then 0 else L) (fun z => slabSymbol (bulkFejer ν B η f j) z) x i k-
            slabSymbol Q x i k‖< τ) ∧
        (∀ {ι : Type} [Fintype ι] (T : ι → ScalarMode) (X : ℝ),X ∈ Icc (0:ℝ) 1 →
          ∀ᶠ n in atTop,
            ‖normalWickPair (n:=n) (M:=m n) (fixedBoard (branchPolynomial T) X) (fixedBoard Q X)-
              (∫ k : SlabWave,scalarPolynomial T (X,k)*
                (∫ t in Ioc 0 (if B=0 then 0 else L),
                  bareDiagonal ν (fun z => slabSymbol (bulkFejer ν B η f j) z) t (X,k)) ∂waveLaw)‖<
              τ+(∫ k : SlabWave,‖scalarPolynomial T (X,k)‖ ∂waveLaw)*(4*τ)) ∧
        ∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,
          let U := hartreeEnergyRoot n (m n) hν zero_le_one (he n) s
          let A := bulkHessian U (packetHessian (wrappedWindow g n) f) B (η/n)
          let H := fun a b => ∫ t in Ioc 0 (min L (B*n)),portPhase (η/n) t*fourthOutput U A t a b
          let V := ((n:ℝ)+1)*area (m n)
          let S := oscillatorySource ν 1 (ε n) (B*n) (η/n)
          let μ := gibbs n (m n) ν 1 (ε n)
          Real.sqrt ((∑ a,∑ b,‖H a b-slabQuantize Q a b‖^2)/V)< r ∧
          ‖(∫ x,S x*fourthWick U H (momentumReverse x) ∂μ)/(V:ℂ)-
            (∫ x,S x*fourthWick U (slabQuantize Q) (momentumReverse x) ∂μ)/(V:ℂ)‖< r := by
  have h := packet_bare_return hν he scale hm hb p η g hg f hf
  unfold BareReturn at h
  filter_upwards [h r rp] with j u
  intro τ tp
  obtain ⟨κ,fk,Q,_,_,gap,read,actual⟩ := u τ tp
  exact ⟨κ,fk,Q,gap,read,actual⟩

end

section
open Filter
open scoped Real Topology Interval SchwartzMap ComplexConjugate
set_option maxHeartbeats 800000

-- R9 §3. This is the mixed position and momentum contraction.
example (ν : ℝ) (f : PacketPoint → ℂ) (X : ℝ) (k : SlabWave) :
    branchMatrix f (X,-k) true false*(bareFrequency ν (X,-k):ℂ)⁻¹=
      -(branchMatrix f (X,k) true false*(bareFrequency ν (X,k):ℂ)⁻¹) :=
  ray_self_reverse ν f (X,k)

-- The two limits are ordered, with one exceptional set for all tests.
example {m : ℕ → ℕ} [∀ n,NeZero (m n)]
    {κ : ℕ → Type} [∀ j,Fintype (κ j)] {Q : ∀ j,κ j → SlabMode}
    {d : PacketPoint → ℂ} (h : RayWickRead m Q d) :
    ∀ᵐ X ∂cellLaw,
      (∃ p : ∀ j,MemLp (fun k : SlabWave => barePolarRead (slabSymbol (Q j)) true (X,k)) 2 waveLaw,
        ∃ q : MemLp (fun k : SlabWave => d (X,k)) 2 waveLaw,
          Tendsto (fun j => (p j).toLp _) atTop (𝓝 (q.toLp _))) ∧
      ∀ {ι : Type} [Fintype ι] (T : ι → ScalarMode),
        ∃ v : ℕ → ℂ,
          (∀ j,Tendsto (fun n => normalWickPair (n:=n) (M:=m n)
            (fixedBoard (branchPolynomial T) X) (fixedBoard (Q j) X)) atTop (𝓝 (v j))) ∧
          Tendsto v atTop (𝓝 (∫ k : SlabWave,scalarPolynomial T (X,k)*d (X,k) ∂waveLaw)) := h

-- R13 (115), original face ray.
example {ν ℓ B L : ℝ} (hν : 0< ν) {m : ℕ → ℕ} [∀ n,NeZero (m n)]
    {ε : ℕ → ℝ} (he : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hm : Tendsto m atTop atTop) (hl : 0<ℓ) (hb : 0≤ B) (p : 0≤ L) (η : ℝ) :
    let a := fun x => faceImpactSymbol ν ℓ η ℓ x true
    let l := if B=0 then 0 else L
    let d := fun x => ∫ t in Ioc 0 l,bareDiagonal ν (branchMatrix a) t x
    (∀ᵐ X ∂cellLaw,Integrable (fun k : SlabWave => raySelfPair ν a (X,k)) waveLaw ∧
      (∫ k : SlabWave,branchMatrix a (X,k) true false*(bareFrequency ν (X,k):ℂ)⁻¹ ∂waveLaw)=0) ∧
    ∃ (κ : ℕ → Type) (_ : ∀ j,Fintype (κ j)) (Q : ∀ j,κ j → SlabMode),
      Tendsto (fun j => ∫ q,(∑ i,∑ k,‖slabSymbol (Q j) (framePoint q) i k-
        (∫ t in Ioc 0 l,bareOutputSymbol ν (branchMatrix a) t (framePoint q) i k)‖^2) ∂frameLaw)
        atTop (𝓝 0) ∧
      Tendsto (fun j => ∫ q,‖barePolarRead (slabSymbol (Q j)) true (framePoint q)-d (framePoint q)‖^2
        ∂frameLaw) atTop (𝓝 0) ∧
      RayWickRead m Q d ∧
      ∀ j,∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,
          let U := hartreeEnergyRoot n (m n) hν zero_le_one (he n) s
          let A := faceHessian U (η/n)
          let H := fun a b => ∫ t in Ioc 0 (min L (B*n)),portPhase (η/n) t*fourthOutput U A t a b
          let V := ((n:ℝ)+1)*area (m n)
          let S := oscillatorySource ν 1 (ε n) (B*n) (η/n)
          let μ := gibbs n (m n) ν 1 (ε n)
          Real.sqrt ((∑ a,∑ b,‖H a b-slabQuantize (Q j) a b‖^2)/V)<1/((j:ℝ)+1) ∧
          ‖(∫ x,S x*fourthWick U H (momentumReverse x) ∂μ)/(V:ℂ)-
            (∫ x,S x*fourthWick U (slabQuantize (Q j)) (momentumReverse x) ∂μ)/(V:ℂ)‖<1/((j:ℝ)+1) := by
  obtain ⟨r,z⟩ := face_ray_return hν he scale hm hl hb p η
  obtain ⟨κ,fk,Q,_,_,h,u⟩ := r
  obtain ⟨_,_,e,_,v,w⟩ := h
  exact ⟨z,κ,fk,Q,e,v,w,u⟩

-- R13 (115), original reflected packet.
example {ν ℓ B L : ℝ} (hν : 0< ν) {m : ℕ → ℕ} [∀ n,NeZero (m n)]
    {ε : ℕ → ℝ} (he : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hm : Tendsto m atTop atTop) (hb : 0≤ B) (p : 0≤ L) (η : ℝ)
    (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1) (f : C(PacketPoint,ℂ)) (hf : MirrorOddSymbol f) :
    let a := reflectedBulkSymbol ν B η f
    let l := if B=0 then 0 else L
    let d := fun x => ∫ t in Ioc 0 l,bareDiagonal ν (branchMatrix a) t x
    (∀ᵐ X ∂cellLaw,Integrable (fun k : SlabWave => raySelfPair ν a (X,k)) waveLaw ∧
      (∫ k : SlabWave,branchMatrix a (X,k) true false*(bareFrequency ν (X,k):ℂ)⁻¹ ∂waveLaw)=0) ∧
    ∃ (κ : ℕ → Type) (_ : ∀ j,Fintype (κ j)) (Q : ∀ j,κ j → SlabMode),
      Tendsto (fun j => ∫ q,(∑ i,∑ k,‖slabSymbol (Q j) (framePoint q) i k-
        (∫ t in Ioc 0 l,bareOutputSymbol ν (branchMatrix a) t (framePoint q) i k)‖^2) ∂frameLaw)
        atTop (𝓝 0) ∧
      Tendsto (fun j => ∫ q,‖barePolarRead (slabSymbol (Q j)) true (framePoint q)-d (framePoint q)‖^2
        ∂frameLaw) atTop (𝓝 0) ∧
      RayWickRead m Q d ∧
      ∀ j,∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,
          let U := hartreeEnergyRoot n (m n) hν zero_le_one (he n) s
          let A := bulkHessian U (packetHessian (wrappedWindow g n) f) B (η/n)
          let H := fun a b => ∫ t in Ioc 0 (min L (B*n)),portPhase (η/n) t*fourthOutput U A t a b
          let V := ((n:ℝ)+1)*area (m n)
          let S := oscillatorySource ν 1 (ε n) (B*n) (η/n)
          let μ := gibbs n (m n) ν 1 (ε n)
          Real.sqrt ((∑ a,∑ b,‖H a b-slabQuantize (Q j) a b‖^2)/V)<1/((j:ℝ)+1) ∧
          ‖(∫ x,S x*fourthWick U H (momentumReverse x) ∂μ)/(V:ℂ)-
            (∫ x,S x*fourthWick U (slabQuantize (Q j)) (momentumReverse x) ∂μ)/(V:ℂ)‖<1/((j:ℝ)+1) := by
  obtain ⟨r,z⟩ := packet_ray_return hν he scale hm hb p η g hg f hf
  obtain ⟨κ,fk,Q,_,_,h,u⟩ := r
  obtain ⟨_,_,e,_,v,w⟩ := h
  exact ⟨z,κ,fk,Q,e,v,w,u⟩

end

section
open Matrix
open scoped Real Topology Interval ComplexConjugate
set_option maxHeartbeats 1000000
variable {n M : ℕ} [NeZero M] {ν : ℝ}
local notation "J₀" => SlabCoord (Site n M)
local notation "U₀" => bareRoot ν n M
local notation "Z₀" => EuclideanSpace ℝ J₀
local notation "a₀" => (fun i : Site n M => energyTestRow U₀ (siteTestRow i))

-- R9 §3, internal contraction before any size limit.
example (hν : 0< ν) (f : PacketPoint → ℂ) (X : ℝ) (i : Site n M) :
    (∑ b : J₀,bareBranchBoard f X (.inr i) b*(a₀ i b:ℂ))=0 ∧
    a₀ i ⬝ᵥ a₀ i=(barePeriodic ν n M)⁻¹ i i :=
  ⟨bare_internal_zero hν f X i,bare_position_variance hν i⟩

-- Physical derivative, sign, single-site variance and the pure degree-four tensor.
example (hν : 0< ν) (f : PacketPoint → ℂ) (X : ℝ) (x : Phase n M) :
    (∑ i : Site n M,((3*(barePeriodic ν n M)⁻¹ i i*x.1 i-x.1 i^3:ℝ):ℂ)*
      fderiv ℝ (fun y => wickTwo (bareBranchBoard f X) (energyChart U₀ y)) x (momentumDirection i))=
      normalTensorRead (energyChart U₀ x) (-symSlots (∑ i,attachThree (a₀ i)
        (∑ b : J₀,bareBranchBoard f X (.inr i) b • fourthSingle (Pi.single b 1)))) :=
  bare_force_pure_fourth hν f X x

-- Each of the four rows propagates under the transpose of the same rotation.
example (hν : 0< ν) (f : PacketPoint → ℂ) (X t : ℝ) (x : Phase n M) :
    bareForce ν f X (decodeEnergy 1
      (shortProp (shortDrift (barePeriodic ν n M) 0) t *ᵥ energyChart 1 x))=
    normalTensorRead (energyChart U₀ x) (bareForceTensor (bareBranchBoard f X)
      (fun i => (bareRotation ν t)ᵀ *ᵥ a₀ i)
      (fun b => (bareRotation ν t)ᵀ *ᵥ Pi.single b 1)) :=
  bare_force_flow hν f X t x

-- Both physical force applications, the same Gaussian sample, no reversal,
-- per-site normalization and both finite traces in the bilinear pairing.
example (hν : 0< ν) (h f : PacketPoint → ℂ) (X t : ℝ) :
    let B := fun (F : Phase n M → ℂ) (x : Phase n M) =>
      ∑ i : Site n M,((3*(barePeriodic ν n M)⁻¹ i i*x.1 i-x.1 i^3:ℝ):ℂ)*
        fderiv ℝ F x (momentumDirection i)
    let G := fun z : Z₀ =>
      let x := decodeEnergy U₀⁻¹ (fun i => z i)
      bareQuadratic ν h X x*B (fun y => B (bareQuadratic ν f X) (bareState ν t y)) x
    let H : Matrix J₀ J₀ ℂ := bareBranchBoard h X
    let A : Matrix J₀ J₀ ℂ := periodicOutput ν (bareBranchBoard f X) t
    Integrable G (energyNormal J₀) ∧
      (∫ z,G z ∂energyNormal J₀)/((((n:ℝ)+1)*area M:ℝ):ℂ)=
        (1/4:ℂ)*(perSiteTrace (H*A)+perSiteTrace (H*Aᵀ)) := by
  intro B G H A
  have v := bare_finite_pair (n:=n) (M:=M) hν h f X t
  exact ⟨v.1,v.2.trans (normal_wick_trace H A)⟩

-- R13 (115) uses exactly these frozen polynomial matrices and the same short interval.
example (hν : 0< ν) {ι κ : Type} [Fintype ι] [Fintype κ]
    (T : ι → ScalarMode) (P : κ → ScalarMode) (X L : ℝ) :
    (∫ t in Ioc 0 L,(∫ z : Z₀,bareForceIntegrand ν (scalarPolynomial T) (scalarPolynomial P)
      X t z ∂energyNormal J₀)/((((n:ℝ)+1)*area M:ℝ):ℂ))=
      normalWickPair (n:=n) (M:=M) (fixedBoard (branchPolynomial T) X)
        (fun a b => ∫ t in Ioc 0 L,periodicOutput ν (fixedBoard (branchPolynomial P) X) t a b) :=
  bare_polynomial_pair hν T P X L

end

section
open Filter
open scoped Topology
set_option maxHeartbeats 1000000
variable {ν L : ℝ} {m : ℕ → ℕ} [∀ n,NeZero (m n)]

-- R9 (77). The two physical forces use one bare Gaussian sample. The
-- single positive branch on the right already includes the trace half.
example (hν : 0< ν) (hm : Tendsto m atTop atTop) {X t : ℝ}
    (hx : X ∈ Icc (0:ℝ) 1) (ht : 0≤ t)
    {ι κ : Type} [Fintype ι] [Fintype κ] (T : ι → ScalarMode) (P : κ → ScalarMode) :
    let h := scalarPolynomial T
    let f := scalarPolynomial P
    Tendsto (fun n => (∫ z : EuclideanSpace ℝ (SlabCoord (Site n (m n))),
      let x := decodeEnergy (bareRoot ν n (m n))⁻¹ (fun i => z i)
      bareQuadratic ν h X x*bareSecondForce ν f X t x ∂energyNormal _)/
        ((((n:ℝ)+1)*area (m n):ℝ):ℂ)) atTop
      (𝓝 (∫ k : SlabWave,h (X,k)*barePolarRead (bareOutputSymbol ν (branchMatrix f) t)
        true (X,k) ∂waveLaw)) :=
  bare_force_limit hν ht hx hm T P

-- Both original inputs. Check the short integral with the volume
-- limit inside the Fejér limit, on one set of positions for every test.
private def checkBareRead (m : ℕ → ℕ) [∀ n,NeZero (m n)] (ν L : ℝ)
    (F : Bool → Bool → PacketPoint → ℂ) (f : PacketPoint → ℂ) : Prop :=
  ∀ᵐ X ∂cellLaw,∀ {ι : Type} [Fintype ι] (T : ι → ScalarMode),
    let h := scalarPolynomial T
    ∃ v : ℕ → ℂ,
      (∀ j,Tendsto (fun n => ∫ t in Ioc 0 L,
        (∫ z,bareForceIntegrand ν h (scalarPolynomial (bareRayModes F j)) X t z
          ∂energyNormal (SlabCoord (Site n (m n))))/((((n:ℝ)+1)*area (m n):ℝ):ℂ))
        atTop (𝓝 (v j))) ∧
      Tendsto v atTop (𝓝 (∫ k : SlabWave,h (X,k)*
        (∫ t in Ioc 0 L,bareDiagonal ν (branchMatrix f) t (X,k)) ∂waveLaw))

private theorem checkBareRead_of {F : Bool → Bool → PacketPoint → ℂ} {f : PacketPoint → ℂ}
    (a : BareRayRead m ν L F f) : checkBareRead m ν L F f := by
  unfold BareRayRead at a
  dsimp only at a
  unfold checkBareRead
  filter_upwards [a] with X b
  intro ι fi T
  exact ⟨_,fun j => (b.2.2.2 T j).2,b.2.2.1.2 T⟩

example (hν : 0< ν) (p : 0≤ L) (hm : Tendsto m atTop atTop) (ℓ η : ℝ) :
    checkBareRead m ν L (faceMatrixEntry ν ℓ η ℓ) (fun x => faceImpactSymbol ν ℓ η ℓ x true) :=
  checkBareRead_of (bare_face_limit hν p hm ℓ η)

example (hν : 0< ν) (p : 0≤ L) (hm : Tendsto m atTop atTop)
    {B : ℝ} (hb : 0≤ B) (η : ℝ) (g : C(PacketPoint,ℂ)) :
    checkBareRead m ν L (bulkEntry ν B η g) (reflectedBulkSymbol ν B η g) :=
  checkBareRead_of (bare_packet_limit hν p hm hb η g)

-- R9 (78). Invariance is pointwise in the initial physical state.
example {n M : ℕ} [NeZero M] (hν : 0< ν) (X t : ℝ) (h : PacketPoint → ℂ) (x : Phase n M) :
    HasDerivAt (fun s => bareQuadratic ν h X (bareState ν s x)) 0 t ∧
    bareQuadratic ν h X (bareState ν t x)=bareQuadratic ν h X x :=
  ⟨bare_test_deriv hν h X x t,bare_test_invariant hν h X x t⟩

end

-- R9 (78). Check the Wick subtraction, both signs and the per-site divisor.
section
open Filter
open scoped Topology
set_option maxHeartbeats 1000000
variable {ν L : ℝ} {n M : ℕ} [NeZero M]

example (ν t : ℝ) (x : Phase n M) :
    let v := fun i => (barePeriodic ν n M)⁻¹ i i
    let y := bareState ν t x
    HasDerivAt (fun s => (1/4:ℂ)*∑ i : Site n M,
      (((bareState ν s x).1 i^4-6*v i*(bareState ν s x).1 i^2+3*v i^2:ℝ):ℂ))
      (∑ i : Site n M,(y.2 i:ℂ)*((y.1 i^3-3*v i*y.1 i:ℝ):ℂ)) t := by
  intro v y
  apply (bare_quartic_deriv ν t x).congr_deriv
  rw [bareScore,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold bareKick
  dsimp only [v,y,bareVariance]
  push_cast
  ring

example (hν : 0< ν) (h f : PacketPoint → ℂ) (X t : ℝ) :
    let V := ((((n:ℝ)+1)*area M:ℝ):ℂ)
    HasDerivAt (fun s => (∫ x : Phase n M,bareQuartic ν x*
      (bareQuadratic ν h X x*bareForce ν f X (bareState ν s x)) ∂bareLaw ν)/V)
      ((∫ x : Phase n M,bareQuadratic ν h X x*bareSecondForce ν f X t x ∂bareLaw ν)/V+
       (∫ x : Phase n M,bareForce ν h X x*bareForce ν f X (bareState ν t x) ∂bareLaw ν)/V) t := by
  have d := bare_parts_deriv (n:=n) (M:=M) hν h f X t
  rw [bare_force_sample] at d
  exact d

example (hν : 0< ν) (h f : PacketPoint → ℂ) (X : ℝ) (p : 0≤ L) :
    bareEndpointPair ν h f X 0 n M=0 ∧
    (∫ t in Ioc 0 L,(∫ z,bareForceIntegrand ν h f X t z
      ∂energyNormal (SlabCoord (Site n M)))/((((n:ℝ)+1)*area M:ℝ):ℂ))=
        -(∫ t in Ioc 0 L,bareWorkPair ν h f X t n M)+bareEndpointPair ν h f X L n M :=
  ⟨bare_endpoint_zero hν h f X,bare_integrated_parts hν h f X p⟩

-- Only the signed combination is passed to the size limit here.
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]

private def checkBareParts (m : ℕ → ℕ) [∀ n,NeZero (m n)] (ν L : ℝ)
    (F : Bool → Bool → PacketPoint → ℂ) (f : PacketPoint → ℂ) : Prop :=
  ∀ᵐ X ∂cellLaw,∀ {ι : Type} [Fintype ι] (T : ι → ScalarMode),
    let h := scalarPolynomial T
    ∃ v : ℕ → ℂ,
      (∀ j,let g := scalarPolynomial (bareRayModes F j)
           Tendsto (fun n => -(∫ s in Ioc 0 L,bareWorkPair ν h g X s n (m n))+
             bareEndpointPair ν h g X L n (m n)) atTop (𝓝 (v j))) ∧
      Tendsto v atTop (𝓝 (∫ k : SlabWave,h (X,k)*
        (∫ t in Ioc 0 L,bareDiagonal ν (branchMatrix f) t (X,k)) ∂waveLaw))

private theorem checkBareParts_of {F : Bool → Bool → PacketPoint → ℂ} {f : PacketPoint → ℂ}
    (a : BarePartsLimit m ν L F f) : checkBareParts m ν L F f := by
  unfold BarePartsLimit at a
  dsimp only at a
  unfold checkBareParts
  filter_upwards [a] with X b
  intro ι fi T
  exact ⟨_,(b T).1,(b T).2⟩

example (hν : 0< ν) (p : 0≤ L) (hm : Tendsto m atTop atTop) (ℓ η : ℝ) :
    checkBareParts m ν L (faceMatrixEntry ν ℓ η ℓ) (fun x => faceImpactSymbol ν ℓ η ℓ x true) :=
  checkBareParts_of (bare_face_parts_limit hν p hm ℓ η)

example (hν : 0< ν) (p : 0≤ L) (hm : Tendsto m atTop atTop)
    {B : ℝ} (hb : 0≤ B) (η : ℝ) (g : C(PacketPoint,ℂ)) :
    checkBareParts m ν L (bulkEntry ν B η g) (reflectedBulkSymbol ν B η g) :=
  checkBareParts_of (bare_packet_parts_limit hν p hm hb η g)

end

-- R9 after (78). Check the coefficient one directly against the
-- physical upper endpoint, including the unmodified evolved force.
section
open Filter
open scoped Topology
set_option maxHeartbeats 1200000
variable {ν L : ℝ} {n M : ℕ} [NeZero M]
local notation "Sites₀" => Site n M
local notation "Legs₀" => SlabCoord Sites₀

example (hν : 0< ν) (h f : PacketPoint → ℂ) (X t : ℝ) :
    let U := bareRoot ν n M
    let a := fun i => energyTestRow U (siteTestRow i)
    let H : Matrix Legs₀ Legs₀ ℂ := bareBranchBoard h X
    let proj := fun x => ∑ i,∑ b,(∑ c,(a i c:ℂ)*H c b)*
      (returnFourth U (a i) (Pi.single b 1) x:ℂ)
    let V := ((((n:ℝ)+1)*area M:ℝ):ℂ)
    (∫ x : Phase n M,bareQuartic ν x*(bareQuadratic ν h X x*
      bareForce ν f X (bareState ν t x)) ∂bareLaw ν)/V=
      (∫ x : Phase n M,proj x*bareForce ν f X (bareState ν t x) ∂bareLaw ν)/V :=
  bare_endpoint_projection hν h f X t

-- Both 6/18 pairings, with a shared displacement, inverse grid factor
-- on every line and reversed wave in the second row. No extra volume.
private noncomputable def checkSpatial (n M : ℕ) [NeZero M] (ν X t : ℝ) (f : PacketPoint → ℂ)
    (V : PacketPoint → Bool → ℂ) :=
  let P := barePositionSide ν 0
  let R := barePositionSide ν t
  let S := bareWorkSide ν f t
  let line := fun (d : Site n M) (a b : PacketPoint → Bool → ℂ) =>
    (∑ k : SlabGrid n M,slabChar k d*
      (∑ j,a (gridPoint X k) j*b (reverseWave (gridPoint X k)) j))/
        ((((n:ℝ)+1)*area M:ℝ):ℂ)
  ∑ d : Site n M,(6*line d P R^3*line d V S+18*line d P R^2*line d V R*line d P S)

example (hν : 0< ν) (h f : PacketPoint → ℂ) (X t : ℝ) :
    bareWorkPair ν h f X t n M=
      checkSpatial n M ν X t f (fun z j => -branchMatrix h z true j) ∧
    bareEndpointPair ν h f X t n M=
      checkSpatial n M ν X t f (fun z j =>
        ∑ b,barePositionSymbol ν 0 z false b*branchMatrix h z b j) :=
  ⟨bare_work_spatial hν h f X t,bare_end_spatial hν h f X t⟩

example (hν : 0< ν) (p : 0≤ L) (h f : PacketPoint → ℂ) (X : ℝ) :
    (∫ t in Ioc 0 L,(∫ z,bareForceIntegrand ν h f X t z ∂energyNormal Legs₀)/
      ((((n:ℝ)+1)*area M:ℝ):ℂ))=
    -(∫ t in Ioc 0 L,checkSpatial n M ν X t f (bareInitialSide h))+
      checkSpatial n M ν X L f (bareEndSide ν h) :=
  bare_spatial_integral hν h f X p

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]

private def checkSpatialLimit (m : ℕ → ℕ) [∀ n,NeZero (m n)] (ν L : ℝ)
    (F : Bool → Bool → PacketPoint → ℂ) (f : PacketPoint → ℂ) : Prop :=
  ∀ᵐ X ∂cellLaw,∀ {ι : Type} [Fintype ι] (T : ι → ScalarMode),
    let h := scalarPolynomial T
    ∃ v : ℕ → ℂ,
      (∀ j,let g := scalarPolynomial (bareRayModes F j)
           Tendsto (fun n => -(∫ s in Ioc 0 L,checkSpatial n (m n) ν X s g (bareInitialSide h))+
             checkSpatial n (m n) ν X L g (bareEndSide ν h)) atTop (𝓝 (v j))) ∧
      Tendsto v atTop (𝓝 (∫ k : SlabWave,h (X,k)*
        (∫ t in Ioc 0 L,bareDiagonal ν (branchMatrix f) t (X,k)) ∂waveLaw))

private theorem checkSpatialLimit_of (hν : 0< ν)
    {F : Bool → Bool → PacketPoint → ℂ} {f : PacketPoint → ℂ}
    (a : BarePartsLimit m ν L F f) : checkSpatialLimit m ν L F f := by
  unfold checkSpatialLimit
  filter_upwards [bare_spatial_ray_limit hν a] with X b
  intro ι fi T
  exact ⟨_,(b T).1,(b T).2⟩

example (hν : 0< ν) (p : 0≤ L) (hm : Tendsto m atTop atTop) (ℓ η : ℝ) :
    checkSpatialLimit m ν L (faceMatrixEntry ν ℓ η ℓ) (fun x => faceImpactSymbol ν ℓ η ℓ x true) :=
  checkSpatialLimit_of hν (bare_face_parts_limit hν p hm ℓ η)

example (hν : 0< ν) (p : 0≤ L) (hm : Tendsto m atTop atTop)
    {B : ℝ} (hb : 0≤ B) (η : ℝ) (g : C(PacketPoint,ℂ)) :
    checkSpatialLimit m ν L (bulkEntry ν B η g) (reflectedBulkSymbol ν B η g) :=
  checkSpatialLimit_of hν (bare_packet_parts_limit hν p hm hb η g)

end

section
open Filter
open scoped Topology ComplexConjugate
set_option maxHeartbeats 1400000
variable {ν L : ℝ} {m : ℕ → ℕ} [∀ n,NeZero (m n)]

example (hm : Tendsto m atTop atTop) (X : ℝ) (a b c d : PacketPoint → ℂ)
    (ha : Continuous (fun k : SlabWave => a (X,k))) (hb : Continuous (fun k : SlabWave => b (X,k)))
    (hc : Continuous (fun k : SlabWave => c (X,k))) (hd : Continuous (fun k : SlabWave => d (X,k))) :
    let u := fun (g : PacketPoint → ℂ) (z : RelativeStep) =>
      ∫ k,g (X,k)*conj (stepWave z k) ∂waveLaw
    Tendsto (fun n => ∑ z : Site n (m n),
      bareGridLine X a z*bareGridLine X b z*bareGridLine X c z*bareGridLine X d z)
      atTop (𝓝 (∑' z,u a z*u b z*u c z*u d z)) := by
  simp_rw [←bare_grid_four_sum]
  exact bare_grid_four_limit hm ha hb hc hd

private noncomputable def checkInfinite (ν X t : ℝ) (f : PacketPoint → ℂ)
    (H : PacketPoint → Bool → ℂ) :=
  let p := barePositionSide ν 0
  let r := barePositionSide ν t
  let s := bareWorkSide ν f t
  let a := shiftLink p r
  6*localFour a a a (shiftLink H s) X+18*localFour a a (shiftLink H r) (shiftLink p s) X

private def checkVolume (m : ℕ → ℕ) [∀ n,NeZero (m n)] (ν L : ℝ)
    (F : Bool → Bool → PacketPoint → ℂ) (f : PacketPoint → ℂ) : Prop :=
  ∀ᵐ X ∂cellLaw,∀ {ι : Type} [Fintype ι] (T : ι → ScalarMode),
    let h := scalarPolynomial T
    let a := fun j => scalarPolynomial (bareRayModes F j)
    let W := fun g t => checkInfinite ν X t g (bareInitialSide h)
    let E := fun g t => checkInfinite ν X t g (bareEndSide ν h)
    (∀ j t,t ∈ Icc (0:ℝ) L →
      Tendsto (fun n => bareWorkPair ν h (a j) X t n (m n)) atTop (𝓝 (W (a j) t))) ∧
    (∀ j t,t ∈ Icc (0:ℝ) L →
      Tendsto (fun n => bareEndpointPair ν h (a j) X t n (m n)) atTop (𝓝 (E (a j) t))) ∧
    (∀ t,t ∈ Icc (0:ℝ) L → Tendsto (fun j => W (a j) t) atTop (𝓝 (W f t))) ∧
    (∀ t,t ∈ Icc (0:ℝ) L → Tendsto (fun j => E (a j) t) atTop (𝓝 (E f t))) ∧
    (∀ j,Tendsto (fun n => ∫ t in Ioc 0 L,bareWorkPair ν h (a j) X t n (m n))
      atTop (𝓝 (∫ t in Ioc 0 L,W (a j) t))) ∧
    Tendsto (fun j => ∫ t in Ioc 0 L,W (a j) t) atTop (𝓝 (∫ t in Ioc 0 L,W f t)) ∧
    IntegrableOn (W f) (Ioc 0 L) ∧ E f 0=0 ∧
    (∫ k : SlabWave,h (X,k)*(∫ t in Ioc 0 L,bareDiagonal ν (branchMatrix f) t (X,k)) ∂waveLaw)=
      -(∫ t in Ioc 0 L,W f t)+E f L

private theorem checkVolume_of {F : Bool → Bool → PacketPoint → ℂ} {f : PacketPoint → ℂ}
    (v : BareVolumeRead m ν L F f) : checkVolume m ν L F f := by
  unfold BareVolumeRead at v
  unfold checkVolume
  filter_upwards [v] with X b
  intro ι fi T
  obtain ⟨w,e,i,z,eq⟩ := b T
  obtain ⟨u,_,t⟩ := bare_time_integral w
  exact ⟨w.size,e.size,w.input,e.input,fun j => (u j).2,t,i,z,eq⟩

example (hν : 0< ν) (p : 0≤ L) (hm : Tendsto m atTop atTop) (ℓ η : ℝ) :
    checkVolume m ν L (faceMatrixEntry ν ℓ η ℓ) (fun x => faceImpactSymbol ν ℓ η ℓ x true) :=
  checkVolume_of (bare_face_volume hν p hm ℓ η)

example (hν : 0< ν) (p : 0≤ L) (hm : Tendsto m atTop atTop)
    {B : ℝ} (hb : 0≤ B) (η : ℝ) (g : C(PacketPoint,ℂ)) :
    checkVolume m ν L (bulkEntry ν B η g) (reflectedBulkSymbol ν B η g) :=
  checkVolume_of (bare_packet_volume hν p hm hb η g)

end

section
open scoped Real ComplexConjugate
set_option maxHeartbeats 1400000
variable {ν : ℝ}

-- The physical position line carries both inverse frequency factors.
example (hν : 0< ν) (X t : ℝ) (k : SlabWave) :
    shiftLink (barePositionSide ν 0) (barePositionSide ν t) (X,k)=
      (legPhase ν t true k+legPhase ν t false k)/(2*(bareFrequency ν (0,k):ℂ)^2) := by
  rw [bare_position_link hν]
  unfold bareWeightedLeg
  ring

example (hν : 0< ν) :
    ∃ C : ℝ,0< C ∧ ∀ t : ℝ,0≤ t → ∀ X z,
      (1+t)^((7:ℝ)/6)*‖∫ k : SlabWave,
        shiftLink (barePositionSide ν 0) (barePositionSide ν t) (X,k)*conj (stepWave z k)
        ∂waveLaw‖≤ C :=
  bare_position_decay hν

-- Both inequalities of R9 (79) with normalized Haar norms and a
-- single constant before the time, the position and both L² inputs.
example (hν : 0< ν) :
    ∃ C : ℝ,0< C ∧ ∀ t : ℝ,0≤ t → ∀ (X : ℝ) (h f : PacketPoint → ℂ),
      MemLp (fun k => h (X,k)) 2 waveLaw → MemLp (fun k => f (X,k)) 2 waveLaw →
      let B := C*(1+t)^(-(7:ℝ)/6)*√(∫ k : SlabWave,‖h (X,k)‖^2 ∂waveLaw)*
        √(∫ k : SlabWave,‖f (X,k)‖^2 ∂waveLaw)
      ‖bareInfinitePair ν f X t (bareInitialSide h)‖≤ B ∧
        ‖bareInfinitePair ν f X t (bareEndSide ν h)‖≤ B := by
  obtain ⟨C,p,b⟩ := bare_pair_decay hν
  refine ⟨C,p,?_⟩
  intro t ht X h f u v
  dsimp only
  rw [←wave_norm_square u,←wave_norm_square v,Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _)]
  exact b t ht X h f u v

private def checkHalfLine (ν C L : ℝ) (f : PacketPoint → ℂ) : Prop :=
  ∀ᵐ X ∂cellLaw,MemLp (fun k => f (X,k)) 2 waveLaw ∧
    ∀ {ι : Type} [Fintype ι] (T : ι → ScalarMode),
      let h := scalarPolynomial T
      let W := fun s => bareInfinitePair ν f X s (bareInitialSide h)
      IntegrableOn W (Ioi 0) ∧
      ‖(∫ k : SlabWave,h (X,k)*(∫ s in Ioc 0 L,bareDiagonal ν (branchMatrix f) s (X,k)) ∂waveLaw)+
        (∫ s in Ioi (0:ℝ),W s)‖≤
        C*(1+L)^(-(1:ℝ)/6)*√(∫ k : SlabWave,‖h (X,k)‖^2 ∂waveLaw)*
          √(∫ k : SlabWave,‖f (X,k)‖^2 ∂waveLaw)

example (hν : 0< ν) :
    ∃ C : ℝ,0< C ∧ ∀ L : ℝ,0≤ L →
      (∀ ℓ η : ℝ,checkHalfLine ν C L (fun x => faceImpactSymbol ν ℓ η ℓ x true)) ∧
      (∀ B : ℝ,0≤ B → ∀ (η : ℝ) (g : C(PacketPoint,ℂ)),
        checkHalfLine ν C L (reflectedBulkSymbol ν B η g)) :=
  bare_physical_tail hν

end

section
open scoped Real
set_option maxHeartbeats 1600000
variable {ν X : ℝ}
local notation "WaveH" => Lp ℂ 2 waveLaw

-- Check the sign before the outer minus in (78), with the four
-- denominators, both signed slots and all three free Haar waves.
example (p : 0< ν) (h f : PacketPoint → ℂ)
    (u : Continuous (fun k : SlabWave => h (X,k)))
    (v : Continuous (fun k : SlabWave => f (X,k))) (t : ℝ) :
    let D := fun (g : PacketPoint → ℂ) (s : FourSigns) (k : FreeWaves) =>
      ∑ i,(waveSign (s i):ℂ)*bareFrequency ν (X,closedWaves k i)*
        (if s i then g (X,closedWaves k i) else g (X,-closedWaves k i))
    bareInfiniteWork ν h f X t=(3/32:ℂ)*∑ s,∫ k,
      (Real.cos (t*wavePhase ν X k s):ℂ)*(D h s k*D f s k/
        (∏ i,(bareFrequency ν (X,closedWaves k i):ℂ)^2)) ∂freeLaw :=
  bare_cos_integral p u v t

private noncomputable def checkQ3 (ν : ℝ) (p : 0< ν) (h f : SlabWave → ℂ) :=
  let D := fun (g : SlabWave → ℂ) (k : FreeWaves) =>
    ∑ i,(waveSign (collisionSigns i):ℂ)*bareFrequency ν (0,collisionWaves k i)*g (collisionWaves k i)
  (9*(π:ℂ)/16)*(∫ k,D h k*D f k/(∏ i,(bareFrequency ν (0,collisionWaves k i):ℂ)^2)
    ∂(regularResonance ν p : Measure FreeWaves))

example (p : 0< ν) (h f : PacketPoint → ℂ)
    (u : Continuous (fun k : SlabWave => h (X,k)))
    (v : Continuous (fun k : SlabWave => f (X,k))) :
    IntegrableOn (bareInfiniteWork ν h f X) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ),bareInfiniteWork ν h f X t)=
      checkQ3 ν p (fun k => h (X,k)) (fun k => f (X,k)) :=
  ⟨bare_half_integrable p u v,bare_continuous_collision p u v⟩

private def checkStrong80 (A : WaveH →L[ℂ] WaveH) (ν C L : ℝ) (f : PacketPoint → ℂ) : Prop :=
  ∀ᵐ X ∂cellLaw,∃ u : MemLp (fun k => f (X,k)) 2 waveLaw,
    ∃ d : MemLp (fun k => ∫ t in Ioc 0 L,bareDiagonal ν (branchMatrix f) t (X,k)) 2 waveLaw,
      ‖d.toLp _+A (u.toLp _)‖≤ C*(1+L)^(-(1:ℝ)/6)*‖u.toLp _‖

-- One bounded operator is fixed by the prescribed regular measure
-- on every L² test. The same operator acts on both original rays.
example (p : 0< ν) :
    ∃ A : WaveH →L[ℂ] WaveH,
      (∀ (h f : SlabWave → ℂ),MemLp h 2 waveLaw → ∀ u : MemLp f 2 waveLaw,
        (∫ k,h k*A (u.toLp _) k ∂waveLaw)=checkQ3 ν p h f) ∧
      ∃ C : ℝ,0< C ∧ ∀ L : ℝ,0≤ L →
        (∀ ℓ η : ℝ,checkStrong80 A ν C L (fun x => faceImpactSymbol ν ℓ η ℓ x true)) ∧
        (∀ B : ℝ,0≤ B → ∀ (η : ℝ) (g : C(PacketPoint,ℂ)),
          checkStrong80 A ν C L (reflectedBulkSymbol ν B η g)) :=
  ⟨bareCollisionOperator ν p,fun _ _ u v => bare_operator_form p u v,bare_physical_strong p⟩

end

section
open Filter
open scoped Topology SchwartzMap
set_option maxHeartbeats 1400000
variable {ν ℓ B : ℝ} {m : ℕ → ℕ} [∀ n,NeZero (m n)] {ε : ℕ → ℝ}
local notation "JointH" => Lp ℂ 2 (cellLaw.prod waveLaw)
local notation "S₀" => (fun n => Site n (m n))
local notation "E₀" => (fun n => SlabCoord (S₀ n))

private def checkJoint80 (p : 0< ν) (C : ℝ) (f : PacketPoint → ℂ) : Prop :=
  ∃ u : MemLp f 2 (cellLaw.prod waveLaw),∃ z : JointH,
    (∀ᵐ X ∂cellLaw,∃ v : MemLp (fun k => f (X,k)) 2 waveLaw,
      (fun k => z (X,k)) =ᵐ[waveLaw] ⇑(bareCollisionOperator ν p (v.toLp _))) ∧
    ∀ L : ℝ,0≤ L → ∃ d : MemLp (fun x => ∫ t in Ioc 0 L,bareDiagonal ν (branchMatrix f) t x)
      2 (cellLaw.prod waveLaw),‖d.toLp _+z‖≤ C*(1+L)^(-(1:ℝ)/6)*‖u.toLp _‖

example (p : 0< ν) :
    ∃ C : ℝ,0< C ∧
      (∀ ℓ η : ℝ,checkJoint80 p C (fun x => faceImpactSymbol ν ℓ η ℓ x true)) ∧
      (∀ b : ℝ,0≤ b → ∀ (η : ℝ) (f : C(PacketPoint,ℂ)),
        checkJoint80 p C (reflectedBulkSymbol ν b η f)) :=
  bare_physical_position p

-- Expand the actual bracket difference. The source lasts Bn even when
-- the fourth output is cut at L. The last term has not been discarded.
private def checkCut115 (p : 0< ν) (he : ∀ n,0≤ ε n) (B η : ℝ)
    (F : ∀ n,Matrix (S₀ n) (S₀ n) ℝ → Matrix (E₀ n) (E₀ n) ℂ)
    (f : PacketPoint → ℂ) (g : 𝓢(ℝ,ℂ)) : Prop :=
  ∃ z : JointH,BarePositionAction ν p f z ∧ ∀ δ : ℝ,0< δ → ∀ᶠ L in atTop,
    ∃ (κ : ℕ → Type) (_ : ∀ j,Fintype (κ j)) (Q : ∀ j,κ j → SlabMode),
      (∀ j a,∃ b : ℤ,∃ c : ℂ,∀ y,(Q j a).coeff y=c*fourier b (unitAngle y)) ∧
      (∀ j x i k,slabSymbol (Q j) (reverseWave x) k i=slabSymbol (Q j) x i k) ∧
      RayFrozenRead m ν (shiftSpan B L) (branchMatrix f) Q ∧
      (∀ j,RaySourceError p he B L η F (Q j) (1/((j:ℝ)+1))) ∧
      ∀ᶠ j in atTop,∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,
        let U := hartreeEnergyRoot n (m n) p zero_le_one (he n) s
        let u := wrappedWindow g n
        let r := sourceRead (n:=n) (M:=m n) ν 1 (ε n) (B*n) (η/n)
        let d := barePolarRead (slabSymbol (Q j)) true
        let w := Lp.compMeasurePreservingₗᵢ ℂ framePoint frame_point_law z
        ‖r (cutReturn U (F n U) (min L (B*n)) 0 (η/n))+
          r (fourthWick U (packetHessianL2 u w))-
          r (fourthWick U (slabQuantize (Q j)-packetHessian u (oddSymbol d)))‖< δ

example (p : 0< ν) (he : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hm : Tendsto m atTop atTop) (hl : 0<ℓ) (hb : 0≤ B) (η : ℝ)
    (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (f : C(PacketPoint,ℂ)) (hf : MirrorOddSymbol f) :
    checkCut115 (m:=m) p he B η (fun n U => faceHessian U (η/n))
      (fun x => faceImpactSymbol ν ℓ η ℓ x true) g ∧
    checkCut115 (m:=m) p he B η
      (fun n U => bulkHessian U (packetHessian (wrappedWindow g n) f) B (η/n))
      (reflectedBulkSymbol ν B η f) g :=
  ⟨face_diagonal_return p he scale hm hl hb η g hg,
    packet_diagonal_return p he scale hm hb η g hg f hf⟩

example (p : 0< ν) {κ : Type} [Fintype κ] (Q : κ → SlabMode)
    (s : ∀ x i j,slabSymbol Q (reverseWave x) j i=slabSymbol Q x i j) :
    let A := bareOddMatrix (slabSymbol Q)
    let D := fun x => 2*(Complex.I*bareFrequency ν x)
    let R := fun x => (D x)⁻¹ •
      (bareProjector true*A x*bareProjector false-bareProjector false*A x*bareProjector true)
    Continuous R ∧ ∀ x,2*ν≤‖D x‖ ∧ (R (reverseWave x))ᵀ=R x ∧ R (reflectWave x)= -R x ∧
      (barePolarDrift ν x)ᴴ*R x+R x*barePolarDrift ν x=
        A x-Matrix.of (branchMatrix (oddSymbol (barePolarRead (slabSymbol Q) true)) x) :=
  ⟨(bare_frozen_commutator p Q s).1,fun x =>
    ⟨bare_polar_gap p x,(bare_frozen_commutator p Q s).2 x⟩⟩

end

section
open Filter
open scoped Topology SchwartzMap
set_option maxHeartbeats 1400000
variable {ν ℓ B : ℝ} {m : ℕ → ℕ} [∀ n,NeZero (m n)] {ε : ℕ → ℝ}
local notation "JointH" => Lp ℂ 2 (cellLaw.prod waveLaw)
local notation "S₀" => (fun n => Site n (m n))
local notation "E₀" => (fun n => SlabCoord (S₀ n))

-- The true temperature source is normalized by the whole volume.
-- In particular the endpoint difference has no extra coupling factor.
example {n M : ℕ} [NeZero M] {e T : ℝ} (p : 0< ν) (v : 0≤ e) (s : 3*e< ν^4)
    (hn : 0< n) (ht : 0≤ T) (ξ : ℝ)
    (A : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℂ) :
    let U := hartreeEnergyRoot n M p zero_le_one v s
    let C := complexStiffness (energyDriftMatrix U)
    let f := fourthWick U A
    let r := sourceRead (n:=n) (M:=M) ν 1 e T ξ
    r (fourthWick U (Cᵀ*A+A*C))=
      (portPhase ξ T*truePair ν 1 e f T-truePair ν 1 e f 0)/(slabVolume n M:ℂ)-
      ((ξ:ℂ)*Complex.I)*r f-
      (e:ℂ)*r (hartreePerturbation (hartreeProfile n M p zero_le_one v s) f) :=
  polar_wick_balance p v s hn ht ξ A

private def checkPolar115 (p : 0< ν) (he : ∀ n,0≤ ε n) (B η : ℝ)
    (F : ∀ n,Matrix (S₀ n) (S₀ n) ℝ → Matrix (E₀ n) (E₀ n) ℂ)
    (f : PacketPoint → ℂ) (g : 𝓢(ℝ,ℂ)) : Prop :=
  ∃ z : JointH,BarePositionAction ν p f z ∧ ∀ δ : ℝ,0< δ → ∀ᶠ L in atTop,
    ∃ (κ : Type) (_ : Fintype κ) (T : κ → SlabMode) (K : ℝ),
      (∀ a,∃ b : ℤ,∃ c : ℂ,∀ y,(T a).coeff y=c*fourier b (unitAngle y)) ∧ 0≤ K ∧
      (∀ n,PairBound (Matrix.of (packetOdd (slabQuantize (n:=n) (M:=m n) T))) K) ∧
      ∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,
        let U := hartreeEnergyRoot n (m n) p zero_le_one (he n) s
        let b := hartreePerturbation (hartreeProfile n (m n) p zero_le_one (he n) s)
        let r := sourceRead (n:=n) (M:=m n) ν 1 (ε n) (B*n) (η/n)
        let w := Lp.compMeasurePreservingₗᵢ ℂ framePoint frame_point_law z
        ‖r (cutReturn U (F n U) (min L (B*n)) 0 (η/n))+
          r (fourthWick U (packetHessianL2 (wrappedWindow g n) w))+
          (ε n:ℂ)*r (b (fourthWick U (packetOdd (slabQuantize T))))‖< δ

example (p : 0< ν) (he : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hm : Tendsto m atTop atTop) (hl : 0<ℓ) (hb : 0≤ B) (η : ℝ)
    (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1) :
    checkPolar115 (m:=m) p he B η (fun n U => faceHessian U (η/n))
      (fun x => faceImpactSymbol ν ℓ η ℓ x true) g :=
  face_polar_balance p he scale hm hl hb η g hg

example (p : 0< ν) (he : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hm : Tendsto m atTop atTop) (hb : 0≤ B) (η : ℝ)
    (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (f : C(PacketPoint,ℂ)) (hf : MirrorOddSymbol f) :
    checkPolar115 (m:=m) p he B η
      (fun n U => bulkHessian U (packetHessian (wrappedWindow g n) f) B (η/n))
      (reflectedBulkSymbol ν B η f) g :=
  packet_polar_balance p he scale hm hb η g hg f hf

end

section
open Filter
open scoped Topology SchwartzMap
set_option maxHeartbeats 1400000
variable {ν ℓ B : ℝ} {m : ℕ → ℕ} [∀ n,NeZero (m n)] {ε : ℕ → ℝ}
local notation "JointH" => Lp ℂ 2 (cellLaw.prod waveLaw)
local notation "S₀" => (fun n => Site n (m n))
local notation "E₀" => (fun n => SlabCoord (S₀ n))

-- R8 (65) in the actual normalization, with no variance, symmetry
-- of the law, or gradient estimate left as an assumption.
example {n M : ℕ} [NeZero M] {e K : ℝ} (p : 0< ν) (he : 0≤ e) (s : 3*e< ν^4)
    (A : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℂ)
    (kp : 0≤ K) (h : PairBound A K) (sym : ∀ i j,A i j=A j i)
    (odd : ∀ i j,A (packetMirror i) (packetMirror j)= -A i j) :
    let U := hartreeEnergyRoot n M p zero_le_one he s
    let f := energyAppellTensor U (referenceGibbs U) (halfSlots A)
    (∫ x,‖hartreePerturbation (hartreeProfile n M p zero_le_one he s) f x‖^2
      ∂gibbs n M ν 1 e)/slabVolume n M≤ trueForceCost ν K :=
  true_force_power p he s kp h sym odd

-- Expand the two full clocks and the wave operator on almost every
-- slice. Neither a polynomial trial nor a nonlinear correction remains.
private def checkFourth115 (p : 0< ν) (he : ∀ n,0≤ ε n) (B η : ℝ)
    (F : ∀ n,Matrix (S₀ n) (S₀ n) ℝ → Matrix (E₀ n) (E₀ n) ℂ)
    (f : PacketPoint → ℂ) (g : 𝓢(ℝ,ℂ)) : Prop :=
  ∃ z : JointH,
    (∀ᵐ X ∂cellLaw,∃ u : MemLp (fun k => f (X,k)) 2 waveLaw,
      (fun k => z (X,k)) =ᵐ[waveLaw] ⇑(bareCollisionOperator ν p (u.toLp _))) ∧
    ∀ δ : ℝ,0< δ → ∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,
      let U := hartreeEnergyRoot n (m n) p zero_le_one (he n) s
      let r := sourceRead (n:=n) (M:=m n) ν 1 (ε n) (B*n) (η/n)
      let w := Lp.compMeasurePreservingₗᵢ ℂ framePoint frame_point_law z
      ‖r (fourthWick U (integratedHessian (Ioc 0 (B*n)) (fourthOutput U (F n U)) (η/n)))+
        r (fourthWick U (packetHessianL2 (wrappedWindow g n) w))‖< δ

example (p : 0< ν) (he : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    {R : ℝ} (hr : 0≤ R) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ R*m n)
    (hl : 0<ℓ) (hb : 0≤ B) (η : ℝ) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1) :
    checkFourth115 (m:=m) p he B η (fun n U => faceHessian U (η/n))
      (fun x => faceImpactSymbol ν ℓ η ℓ x true) g :=
  face_true_fourth_limit p he scale hr aspect hl hb η g hg

example (p : 0< ν) (he : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    {R : ℝ} (hr : 0≤ R) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ R*m n)
    (hb : 0≤ B) (η : ℝ) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (f : C(PacketPoint,ℂ)) (hf : MirrorOddSymbol f) :
    checkFourth115 (m:=m) p he B η
      (fun n U => bulkHessian U (packetHessian (wrappedWindow g n) f) B (η/n))
      (reflectedBulkSymbol ν B η f) g :=
  packet_true_fourth_limit p he scale hr aspect hb η g hg f hf

end

section
open Filter
open scoped Topology SchwartzMap
set_option maxHeartbeats 1400000
variable {ν ℓ B : ℝ} {m : ℕ → ℕ} [∀ n,NeZero (m n)] {ε : ℕ → ℝ}
local notation "JointH" => Lp ℂ 2 (cellLaw.prod waveLaw)
local notation "S₀" => (fun n => Site n (m n))
local notation "E₀" => (fun n => SlabCoord (S₀ n))

-- R13 (115). Specify the original pairing, time, momentum reversal,
-- volume, projection, slice action, sign and frequency integrals.
private def checkReturn115 (p : 0< ν) (he : ∀ n,0≤ ε n) (B : ℝ)
    (F : ∀ n,Matrix (S₀ n) (S₀ n) ℝ → ℝ → Matrix (E₀ n) (E₀ n) ℂ)
    (g : 𝓢(ℝ,ℂ)) (z : ℝ → JointH) (b : ℕ → ℝ → ℂ) : Prop :=
  ∀ d : ℝ,0< d → ∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,
    let U := hartreeEnergyRoot n (m n) p zero_le_one (he n) s
    let c := hartreeProfile n (m n) p zero_le_one (he n) s
    let h := fun η => fourthWick U (fullReturnHessian U (F n U η) (B*n) (η/n))
    let r := fun (η : ℝ) (a : Phase n (m n) → ℂ) =>
      (∫ x,oscillatorySource ν 1 (ε n) (B*n) (η/n) x*a (momentumReverse x)
        ∂gibbs n (m n) ν 1 (ε n))/(slabVolume n (m n):ℂ)
    let l := fun η => b n η*r η (h η)
    let v := fun η => b n η*r η (fourthWick U (packetHessianL2 (wrappedWindow g n)
      (Lp.compMeasurePreservingₗᵢ ℂ framePoint frame_point_law (z η))))
    (∀ η,IsHarmonicTwo U (duhamelForce U c (B*n) (η/n) (fourthWick U (F n U η))) (h η)) ∧
      Integrable l ∧ Integrable v ∧ (∫ η,‖l η+v η‖)< d ∧ ‖(∫ η,l η)+(∫ η,v η)‖< d

private def checkAction115 (p : 0< ν) (f : ℝ → PacketPoint → ℂ) (z : ℝ → JointH) : Prop :=
  Continuous z ∧ (∃ K : ℝ,0≤ K ∧ ∀ η,‖z η‖≤ K) ∧
    ∀ η,∀ᵐ X ∂cellLaw,∃ u : MemLp (fun k => f η (X,k)) 2 waveLaw,
      (fun k => z η (X,k)) =ᵐ[waveLaw] ⇑(bareCollisionOperator ν p (u.toLp _))

example (p : 0< ν) (he : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hl : 0<ℓ) {R : ℝ} (hr : 0≤ R) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ R*m n)
    {α δ : ℝ} (ha : 0< α) (hd : 0< δ) (hb : δ≤ B)
    (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1) :
    ∃ z,checkAction115 p (fun η x => faceImpactSymbol ν ℓ η ℓ x true) z ∧
      checkReturn115 (m:=m) p he B (fun n U η => faceHessian U (η/n)) g z
        (fun n => faceAngularDensity n (α*ε n^2) δ B) := by
  obtain ⟨z,c,k,a,h⟩ := face_frequency_projection p he scale hl hr aspect ha hd hb g hg
  exact ⟨z,⟨c,k,a⟩,h⟩

example (p : 0< ν) (he : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hl : 0<ℓ) {R : ℝ} (hr : 0≤ R) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ R*m n)
    (hb : 0≤ B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (f : C(PacketPoint,ℂ)) (hf : MirrorOddSymbol f) :
    ∃ z,checkAction115 p (fun η => reflectedBulkSymbol ν B η f) z ∧
      ∀ β : 𝓢(ℝ,ℂ),checkReturn115 (m:=m) p he B
        (fun n U η => bulkHessian U (packetHessian (wrappedWindow g n) f) B (η/n)) g z
        (fun _ => β) := by
  obtain ⟨z,c,k,a,h⟩ := packet_frequency_projection p he scale hl hr aspect hb g hg f hf
  exact ⟨z,⟨c,k,a⟩,h⟩

end

section
open Filter
open scoped Topology SchwartzMap
open scoped ContDiff
set_option maxHeartbeats 2000000
variable {ν ℓ B : ℝ} {m : ℕ → ℕ} [∀ n,NeZero (m n)] {ε : ℕ → ℝ}
local notation "JointH" => Lp ℂ 2 (cellLaw.prod waveLaw)

-- R13 (110). Check the full tensor and all fourth normal equations.
example {n M : ℕ} [NeZero M] {e : ℝ} (p : 0< ν) (he : 0≤ e) (s : 3*e< ν^4)
    (A : SlabCoord (Site n M) → SlabCoord (Site n M) → ℂ)
    (sym : ∀ i j,A i j=A j i)
    (odd : ∀ i j,A (packetMirror i) (packetMirror j)= -A i j) (T ξ : ℝ) :
    let W := hartreeEnergyRoot n M p zero_le_one he s
    let c := hartreeProfile n M p zero_le_one he s
    let μ := referenceGibbs W
    let D := duhamelForce W c T ξ (fourthWick W A)
    let Q := fourthWick W (fullReturnHessian W A T ξ)
    let L := ∫ t in Icc 0 T,portPhase ξ t • symSlots (labelledSixth W A t)
    (Integrable D μ ∧ (∫ x,D x ∂μ)=0) ∧ IsHarmonicTwo W D Q ∧ IsTopWickProjection W D L ∧
      ∃ K : ComplexSlots (SlabCoord (Site n M)) 4,
        D-Q=energyAppellTensor W μ K+energyAppellTensor W μ L ∧
        ∀ V : ComplexSlots (SlabCoord (Site n M)) 4,
          D-energyAppellTensor W μ K ∈ orthogonalTests μ (energyAppellTensor W μ V) :=
  return_split p he s sym odd T ξ

-- R13 (112) with (114) and (115). Check both original observables,
-- including the prefactors, sign, momentum reversal and volume divisor.
private def checkWeighted110 {n M : ℕ} [NeZero M] (W : Matrix (Site n M) (Site n M) ℝ)
    (c : Field n M) (ν e B : ℝ) (A : ℝ → SlabCoord (Site n M) → SlabCoord (Site n M) → ℂ)
    (b : ℝ → ℂ) (u : Fin (n+1) → ℂ) (z : ℝ → JointH) (a y : ℂ) (r : ℝ) : Prop :=
  let read := fun (η : ℝ) (f : Phase n M → ℂ) =>
    (∫ x,oscillatorySource ν 1 e (B*n) (η/n) x*f (momentumReverse x)
      ∂gibbs n M ν 1 e)/(slabVolume n M:ℂ)
  let h := fun η => b η*read η
    (duhamelForce W c (B*n) (η/n) (fourthWick W (A η))-
      fourthWick W (fullReturnHessian W (A η) (B*n) (η/n)))
  let v := fun η => b η*read η (fourthWick W (packetHessianL2 u (bareFrameClass (z η))))
  (∀ η,ReturnProjection W c (A η) (B*n) (η/n)) ∧ Integrable h ∧ Integrable v ∧
    dist y (a*((∫ η,h η)-(∫ η,v η)))< r

variable (p : 0< ν) (he : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hl : 0<ℓ) {R : ℝ} (hr : 0≤ R) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ R*m n)
include scale hl hr aspect
local notation "U₀" => (fun n (s : 3*ε n< ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (he n) s)
local notation "c₀" => (fun n (s : 3*ε n< ν^4) => hartreeProfile n (m n) p zero_le_one (he n) s)

example {α δ : ℝ} (ha : 0< α) (hd : 0< δ) (hb : δ≤ B)
    (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1) :
    ∃ z : ℝ → JointH,Continuous z ∧ (∃ K : ℝ,0≤ K ∧ ∀ η,‖z η‖≤ K) ∧
      (∀ η,BarePositionAction ν p (fun x => faceImpactSymbol ν ℓ η ℓ x true) (z η)) ∧
      ∀ r : ℝ,0< r → ∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,
        checkWeighted110 (U₀ n s) (c₀ n s) ν (ε n) B
          (fun η => faceHessian (U₀ n s) (η/n)) (faceAngularDensity n (α*ε n^2) δ B)
          (wrappedWindow g n) z ((ε n:ℂ)^2*((n:ℂ)+1))
          (middleReading (α*ε n^2) (δ*n) (B*n) (faceCorrelationGap (U₀ n s) ν (ε n))) r :=
  face_weighted_return p he scale hl hr aspect ha hd hb g hg

example (hb : 0≤ B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (f : C(PacketPoint,ℂ)) (hf : MirrorOddSymbol f)
    {ψ : ℝ → ℂ} (cp : ContDiff ℝ ∞ ψ) (sp : tsupport ψ ⊆ Ioo 0 (ℓ*B)) :
    ∃ z : ℝ → JointH,Continuous z ∧ (∃ K : ℝ,0≤ K ∧ ∀ η,‖z η‖≤ K) ∧
      (∀ η,BarePositionAction ν p (reflectedBulkSymbol ν B η f) (z η)) ∧
      ∃ β : 𝓢(ℝ,ℂ),(∀ a,0≤ a → (∫ η,β η*portPhase η a)=sourceTimeTest ℓ B ψ a) ∧
      ∀ r : ℝ,0< r → ∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,
        let u := wrappedWindow g n
        checkWeighted110 (U₀ n s) (c₀ n s) ν (ε n) B
          (fun η => bulkHessian (U₀ n s) (packetHessian u f) B (η/n)) β u z ((ε n:ℂ)^2*n)
          (∫ t in Ioc 0 (ℓ*B),ψ t*(responseAtTest ν (ε n) ℓ (packetTest (U₀ n s) u f) t-
            zeroCollisionPair ν ℓ t f)) r :=
  packet_weighted_return p he scale hl hr aspect hb g hg f hf cp sp

end

section
open Filter
open scoped Topology SchwartzMap
open scoped ContDiff
set_option maxHeartbeats 2000000
variable {ν ℓ B : ℝ} {m : ℕ → ℕ} [∀ n,NeZero (m n)] {ε : ℕ → ℝ}
local notation "JointH" => Lp ℂ 2 (cellLaw.prod waveLaw)

-- R12 (106)–(107), with the original reversal, volume and both clocks.
example {n M : ℕ} [NeZero M] {e : ℝ} (p : 0< ν) (he : 0≤ e) (s : 3*e< ν^4)
    (hn : 0< n) (hl : 0<ℓ) {u : Fin (n+1) → ℂ} (hu : cMass u=1) :
    let W := hartreeEnergyRoot n M p zero_le_one he s
    let Q := fun f => fourthWick W (packetHessianL2 u (bareFrameClass f))
    let h := responseVector (M:=M) p he s hn hl hu
    let v := responseVelocity (M:=M) (ℓ:=ℓ) p he s u
    h 0=0 ∧ ContinuousOn h (Ici 0) ∧ Continuous v ∧
    (∀ t,0≤ t → HasDerivWithinAt h (v t) (Ici 0) t) ∧
    (∀ a b : ℝ,0≤ a → 0≤ b → ‖h b-h a‖≤
      shortSourceCost ν (1/ℓ)*Real.sqrt 2*Real.sqrt |b-a|) ∧
    (∀ b : ℝ,0≤ b → ∀ f : JointH,(∫ x,f x*h b x ∂cellLaw.prod waveLaw)=
      (∫ x,oscillatorySource ν 1 e (n*b/ℓ) 0 x*Q f (momentumReverse x)
        ∂gibbs n M ν 1 e)/(slabVolume n M:ℂ)) ∧
    (∀ b : ℝ,∀ f : JointH,(∫ x,f x*v b x ∂cellLaw.prod waveLaw)=
      ((n:ℝ)/ℓ) • ((∫ x,(trueSource ν 1 e ((n:ℝ)/ℓ*b) x:ℂ)*Q f (momentumReverse x)
        ∂gibbs n M ν 1 e)/(slabVolume n M:ℂ))) :=
  slab_response p he s hn hl hu

-- R13 (116), before substituting the propagated collision symbol.
example {n M : ℕ} [NeZero M] {e : ℝ} (p : 0< ν) (he : 0≤ e) (s : 3*e< ν^4)
    (hn : 0< n) (hl : 0<ℓ) (hb : 0≤ B) {u : Fin (n+1) → ℂ} (hu : cMass u=1)
    {ψ : ℝ → ℂ} (cp : ContDiff ℝ ∞ ψ) (sp : tsupport ψ ⊆ Ioo 0 (ℓ*B))
    {β : 𝓢(ℝ,ℂ)} (inv : ∀ t,0≤ t → (∫ η,β η*portPhase η t)=sourceTimeTest ℓ B ψ t)
    {Y : ℝ → JointH} (iY : IntegrableOn Y (Ioc 0 B)) :
    let v := responseVelocity (M:=M) (ℓ:=ℓ) p he s u
    let h := responseVector (M:=M) p he s hn hl hu
    let z := fun η => ∫ a in Ioc 0 B,portPhase η a • Y a
    let x := fun η => β η*(∫ b in Ioc 0 (ℓ*B),portPhase (η/ℓ) b*
      (∫ q,z η q*v b q ∂cellLaw.prod waveLaw))
    let y := fun a => ∫ b in Ioc 0 (ℓ*B),ψ (ℓ*a+b)*(∫ q,Y a q*h b q ∂cellLaw.prod waveLaw)
    Integrable x ∧ IntegrableOn y (Ioc 0 B) ∧ (∫ η,x η)=∫ a in Ioc 0 B,y a :=
  response_packet_kernel p he s hn hl hb hu cp sp inv iY

-- Both actual integrals retain the high return and the sign of the collision term.
private def checkResponse116 {n M : ℕ} [NeZero M] (W : Matrix (Site n M) (Site n M) ℝ)
    (c : Field n M) (ν e ℓ B : ℝ) (A : ℝ → SlabCoord (Site n M) → SlabCoord (Site n M) → ℂ)
    (b : ℝ → ℂ) (u : Fin (n+1) → ℂ) (z : ℝ → JointH) (h₀ v₀ : ℝ → JointH) (a y : ℂ) (r : ℝ) : Prop :=
  let read := fun (η : ℝ) (f : Phase n M → ℂ) =>
    (∫ x,oscillatorySource ν 1 e (B*n) (η/n) x*f (momentumReverse x)
      ∂gibbs n M ν 1 e)/(slabVolume n M:ℂ)
  let h := fun η => b η*read η
    (duhamelForce W c (B*n) (η/n) (fourthWick W (A η))-
      fourthWick W (fullReturnHessian W (A η) (B*n) (η/n)))
  let v := fun η => b η*(∫ t in Ioc 0 (ℓ*B),portPhase (η/ℓ) t*
    (∫ x,z η x*v₀ t x ∂cellLaw.prod waveLaw))
  IsSlabResponse W ν e ℓ u h₀ v₀ ∧ (∀ η,ReturnProjection W c (A η) (B*n) (η/n)) ∧ Integrable h ∧ Integrable v ∧
    dist y (a*((∫ η,h η)-(∫ η,v η)))< r

variable (p : 0< ν) (he : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hl : 0<ℓ) {R : ℝ} (hr : 0≤ R) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ R*m n)
include scale hl hr aspect
local notation "U₀" => (fun n (s : 3*ε n< ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (he n) s)
local notation "c₀" => (fun n (s : 3*ε n< ν^4) => hartreeProfile n (m n) p zero_le_one (he n) s)

example {α δ : ℝ} (ha : 0< α) (hd : 0< δ) (hb : δ≤ B)
    (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1) :
    ∃ z : ℝ → JointH,Continuous z ∧ (∃ K : ℝ,0≤ K ∧ ∀ η,‖z η‖≤ K) ∧
      (∀ η,BarePositionAction ν p (fun x => faceImpactSymbol ν ℓ η ℓ x true) (z η)) ∧
      ∀ r : ℝ,0< r → ∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,
        ∃ hn : 0< n,∃ hu : cMass (wrappedWindow g n)=1,
        let h := responseVector (M:=m n) p (he n) s hn hl hu
        let v := responseVelocity (M:=m n) (ℓ:=ℓ) p (he n) s (wrappedWindow g n)
        checkResponse116 (U₀ n s) (c₀ n s) ν (ε n) ℓ B
          (fun η => faceHessian (U₀ n s) (η/n)) (faceAngularDensity n (α*ε n^2) δ B)
          (wrappedWindow g n) z h v ((ε n:ℂ)^2*((n:ℂ)+1))
          (middleReading (α*ε n^2) (δ*n) (B*n) (faceCorrelationGap (U₀ n s) ν (ε n))) r :=
  face_response_return p he scale hl hr aspect ha hd hb g hg

example (hb : 0≤ B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (f : C(PacketPoint,ℂ)) (hf : MirrorOddSymbol f)
    {ψ : ℝ → ℂ} (cp : ContDiff ℝ ∞ ψ) (sp : tsupport ψ ⊆ Ioo 0 (ℓ*B)) :
    ∃ z : ℝ → JointH,Continuous z ∧ (∃ K : ℝ,0≤ K ∧ ∀ η,‖z η‖≤ K) ∧
      (∀ η,BarePositionAction ν p (reflectedBulkSymbol ν B η f) (z η)) ∧
      ∃ β : 𝓢(ℝ,ℂ),(∀ a,0≤ a → (∫ η,β η*portPhase η a)=sourceTimeTest ℓ B ψ a) ∧
      ∀ r : ℝ,0< r → ∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,
        ∃ hn : 0< n,∃ hu : cMass (wrappedWindow g n)=1,
        let h := responseVector (M:=m n) p (he n) s hn hl hu
        let v := responseVelocity (M:=m n) (ℓ:=ℓ) p (he n) s (wrappedWindow g n)
        let u := wrappedWindow g n
        checkResponse116 (U₀ n s) (c₀ n s) ν (ε n) ℓ B
          (fun η => bulkHessian (U₀ n s) (packetHessian u f) B (η/n)) β u z h v ((ε n:ℂ)^2*n)
          (∫ t in Ioc 0 (ℓ*B),ψ t*((∫ x,f x*h t x ∂cellLaw.prod waveLaw)-
            zeroCollisionPair ν ℓ t f)) r :=
  packet_response_return p he scale hl hr aspect hb g hg f hf cp sp

end

section
open Filter
open scoped Topology SchwartzMap
open scoped ContDiff
set_option maxHeartbeats 2000000
variable {ν ℓ B : ℝ} {m : ℕ → ℕ} [∀ n,NeZero (m n)] {ε : ℕ → ℝ}
local notation "JointH" => Lp ℂ 2 (cellLaw.prod waveLaw)

-- (113) and the original wave operator, including all reflected legs.
example (p : 0< ν) (f : C(PacketPoint,ℂ)) {a : ℝ} (ha : 0≤ a) :
    let ray := fun x : PacketPoint =>
      let k := normalAngle x.2.1
      let d := limitingNormalMass ν x.2.2.1 x.2.2.2
      let j := endpointLeg d x.1 true k a
      ((wallReflectivity d k ^ j : ℝ):ℂ)*
        f (rayEndpoint d x.1 a true k j x.2.2.1 x.2.2.2)
    (⇑(forwardClass ν f a) =ᵐ[cellLaw.prod waveLaw] ray) ∧
      ∀ᵐ X ∂cellLaw,∃ u : MemLp (fun k => ray (X,k)) 2 waveLaw,
        (fun k => jointCollision p (forwardClass ν f a) (X,k)) =ᵐ[waveLaw]
          ⇑(bareCollisionOperator ν p (u.toLp _)) :=
  ⟨forward_class_ae p f ha,forward_collision_slice p f ha⟩

example (p : 0< ν) (hb : 0≤ B) (η : ℝ) (f : C(PacketPoint,ℂ)) (z : JointH)
    (hz : ∀ᵐ X ∂cellLaw,∃ u : MemLp (fun k => reflectedBulkSymbol ν B η f (X,k)) 2 waveLaw,
      (fun k => z (X,k)) =ᵐ[waveLaw] ⇑(bareCollisionOperator ν p (u.toLp _))) :
    z=∫ a in Ioc 0 B,portPhase η a • jointCollision p (forwardClass ν f a) :=
  forward_collision_fourier p hb η f hz

-- The exchange is bilinear, including for complex symbols.
example (p : 0< ν) (g h : JointH) :
    (∫ x,jointCollision p g x*h x ∂cellLaw.prod waveLaw)=
      (∫ x,g x*jointCollision p h x ∂cellLaw.prod waveLaw) :=
  joint_collision_exchange p g h

-- Check the full weak test up to the transport adjoint in (116).
variable (p : 0< ν) (he : ∀ n,0≤ ε n)
local notation "U₀" => (fun n (s : 3*ε n< ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (he n) s)
local notation "c₀" => (fun n (s : 3*ε n< ν^4) => hartreeProfile n (m n) p zero_le_one (he n) s)

example (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hl : 0<ℓ) {R : ℝ} (hr : 0≤ R) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ R*m n)
    (hb : 0≤ B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (f : C(PacketPoint,ℂ)) (hf : MirrorOddSymbol f)
    {ψ : ℝ → ℂ} (cp : ContDiff ℝ ∞ ψ) (sp : tsupport ψ ⊆ Ioo 0 (ℓ*B)) :
    ∃ β : 𝓢(ℝ,ℂ),(∀ a,0≤ a → (∫ η,β η*portPhase η a)=sourceTimeTest ℓ B ψ a) ∧
      ∀ r : ℝ,0< r → ∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,
        ∃ hn : 0< n,∃ hu : cMass (wrappedWindow g n)=1,
        let u := wrappedWindow g n
        let h := responseVector (M:=m n) p (he n) s hn hl hu
        let v := responseVelocity (M:=m n) (ℓ:=ℓ) p (he n) s u
        let W := U₀ n s
        let A := fun η : ℝ => bulkHessian W (packetHessian u f) B (η/n)
        let D := fun η => duhamelForce W (c₀ n s) (B*n) (η/n) (fourthWick W (A η))-
          fourthWick W (fullReturnHessian W (A η) (B*n) (η/n))
        let high := fun η => β η*((∫ x,oscillatorySource ν 1 (ε n) (B*n) (η/n) x*
          D η (momentumReverse x) ∂gibbs n (m n) ν 1 (ε n))/(slabVolume n (m n):ℂ))
        let left := fun t => ψ t*(((∫ x,f x*h t x ∂cellLaw.prod waveLaw)-
          zeroCollisionPair ν ℓ t f)+(∫ w in Ioc 0 t,∫ x,
            forwardClass ν f (w/ℓ) x*jointCollision p (h (t-w)) x ∂cellLaw.prod waveLaw))
        IsSlabResponse W ν (ε n) ℓ u h v ∧
        (∀ η,ReturnProjection W (c₀ n s) (A η) (B*n) (η/n)) ∧ Integrable high ∧
        IntegrableOn left (Ioc 0 (ℓ*B)) ∧
        dist (∫ t in Ioc 0 (ℓ*B),left t) ((ε n:ℂ)^2*n*(∫ η,high η))< r :=
  packet_forward_return p he scale hl hr aspect hb g hg f hf cp sp

end

section
open Filter
open scoped Topology SchwartzMap
open scoped ContDiff
set_option maxHeartbeats 2000000
variable {ν ℓ B : ℝ} {m : ℕ → ℕ} [∀ n,NeZero (m n)] {ε : ℕ → ℝ}
local notation "JointH" => Lp ℂ 2 (cellLaw.prod waveLaw)

-- R13 (113), (116). Check the weights and both directions on the original measure.
example (p : 0< ν) {a : ℝ} (ha : 0≤ a) (s : Bool) (f : JointH) :
    MeasurePreserving (slabRay ν s a) (cellLaw.prod waveLaw) (cellLaw.prod waveLaw) ∧
    ‖rayTransport p s a‖≤1 ∧ Continuous (fun t => rayTransport p s t f) ∧
    (⇑(rayTransport p s a f) =ᵐ[cellLaw.prod waveLaw] fun x =>
      ((wallReflectivity (limitingNormalMass ν x.2.2.1 x.2.2.2) (normalAngle x.2.1) ^
        rayCount ν s a x : ℝ):ℂ)*f (rayLegMap ν s a (rayCount ν s a x) x)) :=
  ⟨slab_ray_law p ha s,ray_transport_norm p s a,ray_transport_cont p s f,ray_transport_ae p s ha f⟩

example (p : 0< ν) {a : ℝ} (ha : 0≤ a) (f g : JointH) :
    (rayTransport p false a).adjoint=rayTransport p true a ∧
    (∫ x,rayTransport p true a f x*g x ∂cellLaw.prod waveLaw)=
      (∫ x,f x*rayTransport p false a g x ∂cellLaw.prod waveLaw) :=
  ⟨ray_transport_adjoint p ha,ray_transport_exchange p ha f g⟩

example (p : 0< ν) (t : ℝ) :
    ⇑(zeroCollisionVector ν ℓ t) =ᵐ[cellLaw.prod waveLaw] fun x =>
      zeroCollisionStep ν ℓ (ℓ*x.1) t x.2 :=
  zero_collision_vector_ae p ℓ t

example (p : 0< ν) (hl : 0<ℓ) (f : C(PacketPoint,ℂ))
    {h : ℝ → JointH} (c : ContinuousOn h (Ici 0)) (t : ℝ) :
    (∫ w in Ioc 0 t,responsePair (forwardClass ν f (w/ℓ)) (jointCollision p (h (t-w))))=
      responsePair ((response_test_mem f).toLp _)
        (∫ w in Ioc 0 t,rayTransport p false (w/ℓ) (jointCollision p (h (t-w)))) :=
  slab_volterra_pair p hl f c t

-- Ambient space-time pairing with the original fourth and sixth returns.
variable (p : 0< ν) (he : ∀ n,0≤ ε n)
local notation "U₀" => (fun n (s : 3*ε n< ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (he n) s)
local notation "c₀" => (fun n (s : 3*ε n< ν^4) => hartreeProfile n (m n) p zero_le_one (he n) s)

example (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hl : 0<ℓ) {R : ℝ} (hr : 0≤ R) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ R*m n)
    (hb : 0≤ B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (f : C(PacketPoint,ℂ)) (hf : MirrorOddSymbol f)
    {ψ : ℝ → ℂ} (cp : ContDiff ℝ ∞ ψ) (sp : tsupport ψ ⊆ Ioo 0 (ℓ*B)) :
    ∃ β : 𝓢(ℝ,ℂ),(∀ a,0≤ a → (∫ η,β η*portPhase η a)=sourceTimeTest ℓ B ψ a) ∧
      ∀ r : ℝ,0< r → ∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,
        ∃ hn : 0< n,∃ hu : cMass (wrappedWindow g n)=1,
        let u := wrappedWindow g n
        let h := responseVector (M:=m n) p (he n) s hn hl hu
        let v := responseVelocity (M:=m n) (ℓ:=ℓ) p (he n) s u
        let W := U₀ n s
        let A := fun η : ℝ => bulkHessian W (packetHessian u f) B (η/n)
        let D := fun η => duhamelForce W (c₀ n s) (B*n) (η/n) (fourthWick W (A η))-
          fourthWick W (fullReturnHessian W (A η) (B*n) (η/n))
        let high := fun η => β η*((∫ x,oscillatorySource ν 1 (ε n) (B*n) (η/n) x*
          D η (momentumReverse x) ∂gibbs n (m n) ν 1 (ε n))/(slabVolume n (m n):ℂ))
        let φ := (slab_product_mem (ℓ*B) cp.continuous f).toLp _
        let y := (slab_weak_mem p ℓ B
          (response_vector_cont (M:=m n) p (he n) s hn hl hu)).toLp _
        IsSlabResponse W ν (ε n) ℓ u h v ∧
        (∀ η,ReturnProjection W (c₀ n s) (A η) (B*n) (η/n)) ∧ Integrable high ∧
        dist (∫ t in Ioc 0 (ℓ*B),∫ x,φ t x*y t x ∂cellLaw.prod waveLaw)
          ((ε n:ℂ)^2*n*(∫ η,high η))< r :=
  packet_weak_return p he scale hl hr aspect hb g hg f hf cp sp

end

section
open Filter
open scoped Topology SchwartzMap
open scoped ContDiff
set_option maxHeartbeats 2000000
variable {ν ℓ B : ℝ} {m : ℕ → ℕ} [∀ n,NeZero (m n)] {ε : ℕ → ℝ}
local notation "JointH" => Lp ℂ 2 (cellLaw.prod waveLaw)

-- R12 §5 and R13 §1. Test the actual limiting measure and the full operators.
example (p : 0< ν) (i : Option Bool) (f : JointH) (hl : 0<ℓ) (t : ℝ)
    (s : Bool) {a : ℝ} (ha : 0≤ a) :
    MeasurePreserving (fun k : FreeWaves =>
      (axisWave i k.1,axisWave i k.2.1,axisWave i k.2.2))
      (regularResonance ν p : Measure FreeWaves) (regularResonance ν p : Measure FreeWaves) ∧
    slabParity.starProjection (jointCollision p f)=jointCollision p (slabParity.starProjection f) ∧
    slabParity.starProjection (rayTransport p s a f)=rayTransport p s a (slabParity.starProjection f) ∧
    slabParity.starProjection (zeroCollisionVector ν ℓ t)=zeroCollisionVector ν ℓ t :=
  ⟨axis_resonance_law p i,project_collision p f,project_transport p s ha f,project_zero_collision p hl t⟩

example : closure {f : JointH | ∃ g : C(PacketPoint,ℂ),SlabTestParity g ∧
    ContDiffOn ℝ ∞ (fun x : ℝ × RealTriple => g (x.1,torusAngles x.2))
      (Icc (0:ℝ) 1 ×ˢ univ) ∧ (response_test_mem g).toLp _=f}=(slabParity : Set JointH) := by
  simpa only [SmoothSlabTest,slabChart,Function.comp_def,and_assoc] using smooth_slab_closure

example {n M : ℕ} [NeZero M] {U : Matrix (Site n M) (Site n M) ℝ}
    {e : ℝ} {u : Fin (n+1) → ℂ} {h v : ℝ → JointH} (a : IsSlabResponse U ν e ℓ u h v) :
    ∀ b c : ℝ,0≤ b → 0≤ c →
      ‖slabParity.orthogonalProjection (h c)-slabParity.orthogonalProjection (h b)‖≤
        responseCost ν ℓ*Real.sqrt |c-b| :=
  (parity_response a).2.2.2.2.1

-- Check (116) in the closed space with the projected response inside the time integral.
variable (p : 0< ν) (he : ∀ n,0≤ ε n)
local notation "U₀" => (fun n (s : 3*ε n< ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (he n) s)
local notation "c₀" => (fun n (s : 3*ε n< ν^4) => hartreeProfile n (m n) p zero_le_one (he n) s)

example (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hl : 0<ℓ) {R : ℝ} (hr : 0≤ R) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ R*m n)
    (hb : 0≤ B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (f : C(PacketPoint,ℂ)) (hm : MirrorOddSymbol f)
    (hy : ∀ x : PacketPoint,x.1 ∈ Icc (0:ℝ) 1 → f (x.1,x.2.1,-x.2.2.1,x.2.2.2)=f x)
    (hz : ∀ x : PacketPoint,x.1 ∈ Icc (0:ℝ) 1 → f (x.1,x.2.1,x.2.2.1,-x.2.2.2)=f x)
    {ψ : ℝ → ℂ} (cp : ContDiff ℝ ∞ ψ) (sp : tsupport ψ ⊆ Ioo 0 (ℓ*B)) :
    ∃ β : 𝓢(ℝ,ℂ),(∀ a,0≤ a → (∫ η,β η*portPhase η a)=sourceTimeTest ℓ B ψ a) ∧
      ∀ r : ℝ,0< r → ∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,
        ∃ hn : 0< n,∃ hu : cMass (wrappedWindow g n)=1,
        let u := wrappedWindow g n
        let h := responseVector (M:=m n) p (he n) s hn hl hu
        let v := responseVelocity (M:=m n) (ℓ:=ℓ) p (he n) s u
        let W := U₀ n s
        let A := fun η : ℝ => bulkHessian W (packetHessian u f) B (η/n)
        let D := fun η => duhamelForce W (c₀ n s) (B*n) (η/n) (fourthWick W (A η))-
          fourthWick W (fullReturnHessian W (A η) (B*n) (η/n))
        let high := fun η => β η*((∫ x,oscillatorySource ν 1 (ε n) (B*n) (η/n) x*
          D η (momentumReverse x) ∂gibbs n (m n) ν 1 (ε n))/(slabVolume n (m n):ℂ))
        let φ := parityProduct (ℓ*B) cp.continuous f
        let y := parityWeakVector p ℓ B (response_vector_cont (M:=m n) p (he n) s hn hl hu)
        let h' := slabParity.starProjection ∘ h
        IsSlabResponse W ν (ε n) ℓ u h v ∧
        (∀ η,ReturnProjection W (c₀ n s) (A η) (B*n) (η/n)) ∧ Integrable high ∧
        ((fun t => (y t : JointH)) =ᵐ[volume.restrict (Ioc 0 (ℓ*B))] fun t =>
          h' t+(∫ w in Ioc 0 t,rayTransport p false (w/ℓ) (jointCollision p (h' (t-w))))-
            zeroCollisionVector ν ℓ t) ∧
        dist (∫ t in Ioc 0 (ℓ*B),∫ x,(φ t : JointH) x*(y t : JointH) x ∂cellLaw.prod waveLaw)
          ((ε n:ℂ)^2*n*(∫ η,high η))< r := by
  have hf : SlabTestParity f := by
    rintro (_|(_|_)) x hx
    · exact (hm x hx).trans (neg_one_mul _).symm
    · exact (hz x hx).trans (one_mul _).symm
    · exact (hy x hx).trans (one_mul _).symm
  exact packet_parity_return p he scale hl hr aspect hb g hg f hf cp sp

end

section
open Filter
open scoped Topology SchwartzMap
open scoped ContDiff
set_option maxHeartbeats 2000000
variable {ν ℓ B : ℝ} {m : ℕ → ℕ} [∀ n,NeZero (m n)] {ε : ℕ → ℝ}
local notation "JointH" => Lp ℂ 2 (cellLaw.prod waveLaw)


variable {δ α z : ℝ}

-- R12 §6 item 3, in the original variables and with the entire dX dk pairing.
example (p : 0< ν) (hl : 0<ℓ) (n : ℕ) (hz : 0≤ z) (hd : 0< δ) (hB : δ≤ B)
    {Z y v : ℝ → JointH} (c : Continuous Z) (k : ∃ C : ℝ,0≤ C ∧ ∀ η,‖Z η‖≤ C)
    (action : ∀ η,BarePositionAction ν p (fun x => faceImpactSymbol ν ℓ η ℓ x true) (Z η))
    (o : y 0=0) (cy : Continuous y) (d : Continuous v)
    (g : ∀ b,0≤ b → HasDerivWithinAt y (v b) (Ici 0) b) :
    (∫ η,faceAngularDensity n z δ B η*responseTransform ℓ B η v (Z η))=
      ∫ h in Ioc δ B,(((z*n)^2*h*Real.exp (-(z*n)*h)/(ℓ*h):ℝ):ℂ)*
        (∫ b in Ioc 0 (ℓ*h),responsePair (forwardCumulative ν ℓ (ℓ*h-b)) (jointCollision p (y b))) := by
  rw [face_fixed_triangle p hl n hz hd hB c k action o cy d g]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with h hh
  rw [tent_slope_weight _ _ (hd.trans hh.1)]
  simp only [recordWeight,faceTimeRead,faceDrive,joint_collision_exchange]

example (p : 0< ν) (hl : 0<ℓ) (t : ℝ) :
    ⇑(forwardCumulative ν ℓ t) =ᵐ[cellLaw.prod waveLaw] fun x =>
      zeroCollisionStep ν ℓ (ℓ*x.1) t (-x.2.1,x.2.2) :=
  forward_cumulative_reverse p hl t

-- R13 (117), including the minus sign, the Jacobian and the actual time space.
example (p : 0< ν) (hl : 0<ℓ) (ha : 0< α) (hd : 0< δ) (hB : δ≤ B) :
    let W := fun b y : ℝ => if b≤ y/α then
      ((y*Real.exp (-y)/(y/α):ℝ):ℂ) • jointCollision p (forwardCumulative ν ℓ (y/α-b)) else 0
    (∀ b,IntegrableOn (W b) (Ioc (α*δ*ℓ) (α*B*ℓ))) ∧
    ((fun b => (faceWeightVector p ℓ α δ B b : JointH)) =ᵐ[volume.restrict (Ioc 0 (ℓ*B))]
      fun b => (-(ℓ:ℂ)) • ∫ y in Ioc (α*δ*ℓ) (α*B*ℓ),W b y) :=
  ⟨face_weight_integrable p hl ha hd hB,(face_weight_ae p ℓ α δ B).trans
    (ae_of_all _ (face_weight_formula p hl ha hd hB))⟩

variable (p : 0< ν) (he : ∀ n,0≤ ε n)
local notation "U₀" => (fun n (s : 3*ε n< ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (he n) s)
local notation "c₀" => (fun n (s : 3*ε n< ν^4) => hartreeProfile n (m n) p zero_le_one (he n) s)

example (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hl : 0<ℓ) {R : ℝ} (hr : 0≤ R) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ R*m n)
    (ha : 0< α) (hd : 0< δ) (hB : δ≤ B)
    (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1) :
    ∀ r : ℝ,0< r → ∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,
      ∃ hn : 0< n,∃ hu : cMass (wrappedWindow g n)=1,
      let u := wrappedWindow g n
      let h := responseVector (M:=m n) p (he n) s hn hl hu
      let v := responseVelocity (M:=m n) (ℓ:=ℓ) p (he n) s u
      let W := U₀ n s
      let A := fun η : ℝ => faceHessian W (η/n)
      let D := fun η => duhamelForce W (c₀ n s) (B*n) (η/n) (fourthWick W (A η))-
        fourthWick W (fullReturnHessian W (A η) (B*n) (η/n))
      let high := fun η => faceAngularDensity n (α*ε n^2) δ B η*
        ((∫ x,oscillatorySource ν 1 (ε n) (B*n) (η/n) x*D η (momentumReverse x)
          ∂gibbs n (m n) ν 1 (ε n))/(slabVolume n (m n):ℂ))
      let y := parityTimeResponse (ℓ*B) (response_vector_cont (M:=m n) p (he n) s hn hl hu)
      IsSlabResponse W ν (ε n) ℓ u h v ∧
      (∀ η,ReturnProjection W (c₀ n s) (A η) (B*n) (η/n)) ∧ Integrable high ∧
      dist (middleReading (α*ε n^2) (δ*n) (B*n) (faceCorrelationGap W ν (ε n)))
        ((∫ b in Ioc 0 (ℓ*B),∫ x,(faceWeightVector p ℓ α δ B b : JointH) x*
          (y b : JointH) x ∂cellLaw.prod waveLaw)+(ε n:ℂ)^2*((n:ℂ)+1)*(∫ η,high η))< r :=
  face_weak_return p he scale hl hr aspect ha hd hB g hg

end

section
open Filter
open scoped Topology SchwartzMap
open scoped ContDiff
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
variable {ν ℓ B : ℝ}
local notation "JointH" => Lp ℂ 2 (cellLaw.prod waveLaw)

-- R13 (118), with the physical time variable in both directions.
example (p : 0< ν) (hl : 0<ℓ) (f : ParityTimeSpace (ℓ*B)) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 (ℓ*B)), (timeVolterra p ℓ (ℓ*B) true f t : JointH)=
      ∫ w in Ioc 0 (ℓ*B-t),jointCollision p (rayTransport p true (w/ℓ) (f (t+w))) :=
  time_volterra_backward p hl f

example (p : 0< ν) (hl : 0<ℓ) (f : ParityTimeSpace (ℓ*B)) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 (ℓ*B)), (timeVolterra p ℓ (ℓ*B) false f t : JointH)=
      ∫ w in Ioc 0 t,rayTransport p false (w/ℓ) (jointCollision p (f (t-w))) :=
  time_volterra_forward p hl f (y:=fun t => (f t : JointH)) (Filter.EventuallyEq.refl _ _)

example (p : 0< ν) (hl : 0<ℓ) (f g : ParityTimeSpace (ℓ*B)) :
    (∫ t in Ioc 0 (ℓ*B),responsePair (timeVolterra p ℓ (ℓ*B) true f t) (g t))=
      ∫ t in Ioc 0 (ℓ*B),responsePair (f t) (timeVolterra p ℓ (ℓ*B) false g t) :=
  time_volterra_pair p hl f g

example (p : 0< ν) (hl : 0<ℓ) (hb : 0≤ B) (s : Bool) (j : ℕ) :
    ‖timeVolterra p ℓ (ℓ*B) s ^ j‖ ≤ (ℓ*B*‖jointCollision p‖)^j / (j.factorial:ℝ) :=
  time_volterra_power p ℓ (mul_nonneg hl.le hb) s j

example (p : 0< ν) (hl : 0<ℓ) (hb : 0≤ B) (s : Bool) :
    let K := timeVolterra p ℓ (ℓ*B) s
    Summable (fun j : ℕ => (-K)^j) ∧
    (1+K)*(∑' j : ℕ,(-K)^j)=1 ∧ (∑' j : ℕ,(-K)^j)*(1+K)=1 :=
  ⟨time_neumann p ℓ (mul_nonneg hl.le hb) s,time_resolvent_right p ℓ (mul_nonneg hl.le hb) s,
    time_resolvent_left p ℓ (mul_nonneg hl.le hb) s⟩

example (p : 0< ν) (hl : 0<ℓ) (hb : 0≤ B) (α δ : ℝ) {y : ℝ → JointH}
    (c : ContinuousOn y (Ici 0)) :
    let P := faceWeightVector p ℓ α δ B
    let φ := (∑' j : ℕ,(-timeVolterra p ℓ (ℓ*B) true)^j) P
    let h := (∑' j : ℕ,(-timeVolterra p ℓ (ℓ*B) false)^j) (timeFree p ℓ B)
    parityTimePair φ (parityWeakVector p ℓ B c)=
      parityTimePair P (parityTimeResponse (ℓ*B) c)-parityTimePair P h :=
  prescribed_test_cancel p hl hb α δ c

end

section
open Filter
open scoped Topology SchwartzMap
open scoped ContDiff
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
variable {ν ℓ B : ℝ}
local notation "JointH" => Lp ℂ 2 (cellLaw.prod waveLaw)


variable {α δ τ : ℝ}
local notation "src" => drivenSourceField
local notation "jointLaw" => Measure.prod cellLaw waveLaw

-- R1 Green identity on both outgoing half-spaces, with the original ray weight.
example (p : 0< ν) (hl : 0<ℓ) (f : JointH) :
    (∫ r in Ioc 0 τ,∫ w,impactSign (exitSide w)*
      ((exitSpeed ν w*(1-exitReflection ν w)/2:ℝ):ℂ)*
      ((rayEnergy ν false (max (r/ℓ) 0) (exitPoint w):ℂ)*
        f (slabRay ν false (max (r/ℓ) 0) (exitPoint w))) ∂waveLaw)=
    (ℓ:ℂ)*(∫ x,zeroCollisionStep ν ℓ (ℓ*x.1) τ (reflectNormal x.2)*f x ∂jointLaw) :=
  reflected_green_step p hl τ f

example (p : 0< ν) :
    Measurable (src p ℓ B) ∧
    Integrable (src p ℓ B) ((volume.restrict (Ioc 0 (ℓ*B))).prod jointLaw) ∧
    ∀ᵐ b ∂volume.restrict (Ioc 0 (ℓ*B)),
      (fun x => src p ℓ B (b,x)) =ᵐ[jointLaw] ⇑(jointCollision p (drivenTime p ℓ B b)) :=
  driven_source_represents p ℓ B

example (p : 0< ν) (hl : 0<ℓ) (hb : 0≤ B) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 (ℓ*B)), ∀ᵐ x ∂jointLaw,
      Integrable (fun b => collisionRay ν ℓ (src p ℓ B) t (b,x)) (volume.restrict (Ioc 0 t)) ∧
      (drivenTime p ℓ B t : JointH) x=zeroCollisionStep ν ℓ (ℓ*x.1) t x.2-
        ∫ b in Ioc 0 t,(rayEnergy ν false (max ((t-b)/ℓ) 0) x:ℂ)*
          src p ℓ B (b,slabRay ν false (max ((t-b)/ℓ) 0) x) :=
  characteristic_bulk p hl hb (driven_source_represents p ℓ B)

example (p : 0< ν) (hl : 0<ℓ) (ht : τ≤ℓ*B) :
    ∀ᵐ q ∂(volume.restrict (Ioc 0 τ)).prod waveLaw,
      IntegrableOn (exitSource ν ℓ (src p ℓ B) q) (Ioo 0 q.1) ∧
      drivenCharacteristic ν ℓ (src p ℓ B) q.1 (exitPoint q.2)=
        freeExit ν ℓ q-∫ b in Ioo 0 q.1,exitSource ν ℓ (src p ℓ B) q b := by
  filter_upwards [driven_exit_integrable p hl ht (driven_source_represents p ℓ B)] with q i
  exact ⟨i,characteristic_exit ..⟩

-- Expand both R1 readings, including the common injected bath term.
example (p : 0< ν) (hl : 0<ℓ) (ht : τ≤ℓ*B) :
    let J := fun g : ℝ × SlabWave → ℂ =>
      (∫ t in Ioc 0 τ,∫ w,impactSign (exitSide w)*
        ((exitSpeed ν w*(1-exitReflection ν w)/2:ℝ):ℂ)*
        (impactSign (exitSide w)/2-g (t,w)) ∂waveLaw)/(τ:ℂ)
    J (freeExit ν ℓ)-J (drivenExit ν ℓ (src p ℓ B))=
      (-(ℓ:ℂ)/(τ:ℂ))*(∫ b in Ioc 0 τ,∫ x,zeroCollisionStep ν ℓ (ℓ*x.1) (τ-b)
        (reflectNormal x.2)*(jointCollision p (drivenTime p ℓ B b)) x ∂jointLaw) :=
  driven_bath_formula p hl ht (driven_source_represents p ℓ B)

example (p : 0< ν) (hl : 0<ℓ) (ha : 0< α) (hd : 0< δ) (hB : δ≤ B) :
    parityTimePair (faceWeightVector p ℓ α δ B) (drivenTime p ℓ B)=
      ∫ y in Ioc (α*δ*ℓ) (α*B*ℓ),((y*Real.exp (-y):ℝ):ℂ)*
        (bathAverage ν (freeExit ν ℓ) (y/α)-bathAverage ν (drivenExit ν ℓ (src p ℓ B)) (y/α)) :=
  prescribed_bath_target p hl ha hd hB

example (p : 0< ν) (hl : 0<ℓ) (ha : 0< α) (hd : 0< δ) (hB : δ≤ B)
    {y : ℝ → JointH} (c : ContinuousOn y (Ici 0)) :
    parityTimePair (prescribedTest p ℓ α δ B) (parityWeakVector p ℓ B c)=
      parityTimePair (faceWeightVector p ℓ α δ B) (parityTimeResponse (ℓ*B) c)-
        bathWindowGap ν ℓ α δ B (src p ℓ B) :=
  prescribed_bath_cancel p hl ha hd hB c

end

section
open Filter
open scoped Topology SchwartzMap ContDiff
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false
variable {ν ℓ α δ B : ℝ}
local notation "JointH" => Lp ℂ 2 (cellLaw.prod waveLaw)

-- The list is chosen before the microscopic sequence, in the original symmetry space.
example (p : 0< ν) :
    Tendsto (fun j => ((prescribedLists p ℓ α δ B j).map fun a =>
      parityProduct (ℓ*B) a.smooth.continuous (parityPolynomial a.poly)).sum)
      atTop (𝓝 (prescribedTest p ℓ α δ B)) :=
  prescribed_lists_tendsto p ℓ α δ B

example (a : FixedProduct (ℓ*B)) :
    ContDiff ℝ ∞ a.ψ ∧ tsupport a.ψ ⊆ Ioo 0 (ℓ*B) ∧
      SmoothSlabTest (parityPolynomial a.poly) :=
  ⟨a.smooth,a.inside,parity_polynomial_smooth _⟩

-- The same cost works on every board, for every pair of time tests.
example (p : 0< ν) (hl : 0<ℓ) {n M : ℕ} [NeZero M] {e : ℝ}
    {V : Matrix (Site n M) (Site n M) ℝ} {u : Fin (n+1) → ℂ} {y v : ℝ → JointH}
    (h : IsSlabResponse V ν e ℓ u y v) (φ ψ : ParityTimeSpace (ℓ*B)) :
    dist (parityTimePair φ (parityWeakVector p ℓ B h.2.1))
      (parityTimePair ψ (parityWeakVector p ℓ B h.2.1)) ≤ ‖φ-ψ‖*weakCost p ℓ B :=
  weak_substitution p hl B h φ ψ

-- Expand both input Hessians and both signs, with N=n+1 even at finite n.
example {n M : ℕ} [NeZero M] (V : Matrix (Site n M) (Site n M) ℝ)
    (u : Fin (n+1) → ℂ) (z η : ℝ) (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ))
    (l : List (FixedProduct (ℓ*B))) :
    totalInput V u z δ B η β l =
      faceAngularDensity n z δ B η • faceHessian V (η/n) +
        ((n:ℂ)/(n+1)) • (l.map fun a => β a η •
          bulkHessian V (packetHessian u (parityPolynomial a.poly)) B (η/n)).sum := rfl

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)] {ε : ℕ → ℝ}
  (p : 0< ν) (he : ∀ n,0≤ ε n)
  (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
  (hl : 0<ℓ) {R : ℝ} (hr : 0≤ R) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ R*m n)
  (ha : 0< α) (hd : 0< δ) (hB : δ≤ B)
  (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
local notation "V" => (fun n (s : 3*ε n< ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (he n) s)
local notation "C₀" => (fun n (s : 3*ε n< ν^4) => hartreeProfile n (m n) p zero_le_one (he n) s)
local notation "F" => (fun n s (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) j η =>
  totalInput (V n s) (wrappedWindow g n) (α*ε n^2) δ B η β (prescribedLists p ℓ α δ B j))
local notation "r" => (fun n s β j η => sourceRead ν 1 (ε n) (B*n) (η/n)
  (highReturn (V n s) (C₀ n s) (F n s β j η) (B*n) (η/n)))

-- Check (119) on the actual return, including eventual validity of the projection
-- on the same boards. No convergence of the unknown microscopic response is assumed.
include scale hl hr aspect ha hd hB hg in
example :
    ∃ β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ),
      (∀ a t,0≤ t → (∫ η,β a η*portPhase η t)=sourceTimeTest ℓ B a.ψ t) ∧
      (∀ j,∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,0< n ∧ cMass (wrappedWindow g n)=1 ∧
        (∀ η,ReturnProjection (V n s) (C₀ n s) (F n s β j η) (B*n) (η/n)) ∧
        Integrable (r n s β j)) ∧
      Tendsto (fun j => limsup (fun n => if s : 3*ε n< ν^4 then
        ‖middleReading (α*ε n^2) (δ*n) (B*n) (faceCorrelationGap (V n s) ν (ε n))-
          prescribedBathGap p ℓ α δ B-(ε n:ℂ)^2*((n:ℂ)+1)*(∫ η,r n s β j η)‖
        else 0) atTop) atTop (𝓝 0) :=
  middle_return_limit p he scale hl hr aspect g hg ha hd hB

end

section
open SlabHeat3D.EulerSum Finset
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
variable {V E : Type*} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype E] [DecidableEq E]
  {n M : ℕ} [NeZero M]
local notation "SiteI" => Site n M

-- The sum uses all site assignments once, with edge multiplicities and both ends
-- of a loop counted in the degree. No traversal is supplied by the caller.
example (a b : E → V)
    (even : ∀ v,Even (∑ e,((if a e=v then 1 else 0)+(if b e=v then 1 else 0) : ℕ)))
    (conn : ∀ t : Finset V,t.Nonempty → (∀ e,a e ∈ t ↔ b e ∈ t) → ∀ v,v ∈ t)
    (A : E → SiteI → SiteI → ℂ) (w : V → SiteI → ℂ) (C : E → ℝ) (D : V → ℝ)
    (c : ∀ e,‖energyOp (A e)‖≤ C e) (d : ∀ v i,‖w v i‖≤ D v) :
    ‖(∑ f : V → SiteI,(∏ v,w v (f v)) * ∏ e,A e (f (a e)) (f (b e))) /
      (slabVolume n M : ℂ)‖ ≤ (∏ v,D v)*∏ e,C e :=
  slab_graph_bound (a:=a) (b:=b) even conn c d

-- The normal coordinate is signed and has no wrap. Missing rows are zero.
example (u : Offset n M) (A : SiteI → SiteI → ℂ) :
    ‖energyOp (fun p j => ∑ q : SiteI,
      if ((⟨n+q.1.val-p.1.val,by omega⟩ : Fin (2*n+1)),
        q.2.1-p.2.1,q.2.2-p.2.2)=u then A q j else 0)‖≤‖energyOp A‖ :=
  shift_rows_bound u A

example {L : Type*} [Fintype L] [DecidableEq L] (μ : Measure (Phase n M))
    (b : Option L → Bool) (w : SiteI → ℂ) (p : SiteI) (z : L → SiteI) :
    physicalVertex μ b w p z =
      if Fintype.card L=0 then w p else
        w p*(jointCumulant μ (fun i x => energyChart 1 x
          (if b i then Sum.inr (i.elim p z) else Sum.inl (i.elim p z))) univ : ℂ) := rfl

-- Expand the original graph with unshifted occurrence labels. Both endpoint laws
-- and the precise hypotheses still required of the edges are visible here.
example {ν g ε : ℝ} (p : 0< ν) (hg : 0≤ g) (he : 0≤ ε) (hs : 3*ε< ν^4)
    {K : V → Type*} [∀ v,Fintype (K v)] [∀ v,DecidableEq (K v)]
    (a b : E → V) (leg : ∀ e,Option (K (a e)))
    (even : AllEven a b univ) (conn : Connected a b)
    (component : ∀ v,Option (K v) → Bool)
    (w : V → SiteI → ℂ) (D : V → ℝ) (d : ∀ v i,‖w v i‖≤ D v)
    (A A' : E → SiteI → SiteI → ℂ) (C : E → ℝ)
    (c : ∀ e,‖energyOp (A e)‖≤ C e) (c' : ∀ e,‖energyOp (A' e)‖≤ C e)
    (dc : ∀ e,‖energyOp (A' e-A e)‖≤ ε*C e) :
    let Q := fun (μ : Measure (Phase n M)) (P : E → SiteI → SiteI → ℂ) =>
      ∑ f : V → SiteI,∑ z : ∀ v,K v → SiteI,
        (∏ v,physicalVertex μ (component v) (w v) (f v) (z v)) *
        ∏ e,P e ((leg e).elim (f (a e)) (z (a e))) (f (b e))
    let realSum := Q (gibbs n M ν g ε) A'
    let harmonicSum := Q (referenceGibbs (hartreeEnergyRoot n M p hg he hs)) A
    let bound := (∏ v,D v*vertexCost ν g (Fintype.card (K v)))*(∏ e,C e)
    ‖realSum/(slabVolume n M:ℂ)‖≤ bound ∧
    ‖(realSum-harmonicSum)/(slabVolume n M:ℂ)‖≤
      ((Fintype.card V:ℝ)+Fintype.card E)*(ε*bound) :=
  physical_graph_comparison p hg he hs leg even conn component d c c' dc

end

section
open SlabHeat3D.EulerSum Finset
open scoped ComplexConjugate
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false
variable {α : Type*} [Fintype α] [DecidableEq α]

-- A mixed block must exist. Other blocks may lie entirely within one slot.
example (A s : Finset α) (p : Finpartition s) :
    p ∈ joinedEven A s ↔
      (∃ b ∈ p.parts,(b ∩ A).Nonempty ∧ (b\A).Nonempty) ∧ ∀ b ∈ p.parts,Even b.card := by
  simp only [joinedEven,mem_filter,mem_joined,MeetsBoth]

variable {n M : ℕ} [NeZero M] {ν ε : ℝ} (hν : 0< ν) (he : 0≤ ε) (hs : 3*ε< ν^4)
local notation "ref" => referenceGibbs (hartreeEnergyRoot n M hν zero_le_one he hs)
local notation "law" => gibbs n M ν 1 ε

-- Compare the two *harmonic* Wick factors with their actual means.
-- Repeated labels may be evaluated at identical linear functionals.
example (r : α → Phase n M →L[ℝ] ℝ) (A s : Finset α) :
    let f := fun i x => r i x
    let u := appellCoefficient ref f (s ∩ A)
    let v := appellCoefficient ref f (s\A)
    (∫ x,u x*v x ∂law)-(∫ x,u x ∂law)*(∫ x,v x ∂law)=
      ∑ p ∈ joinedEven A s,∏ b ∈ p.parts,
        if b.card=2 then (∫ x,∏ i ∈ b,r i x ∂law)-
          (if (b ∩ A).Nonempty ∧ (b\A).Nonempty then 0 else ∫ x,∏ i ∈ b,r i x ∂ref)
        else jointCumulant law f b :=
  gibbs_wick_partitions hν zero_le_one he hs r A s

-- Check the pre-contraction strength of R10 (84) on raw q and p.
example (t u : Bool) :
    let z := fun (b : Bool) (i : Site n M) (x : Phase n M) =>
      energyChart 1 x (if b then Sum.inr i else Sum.inl i)
    ‖energyOp (fun i j =>
      (((∫ x,z t i x*z u j x ∂law)-(∫ x,z t i x*z u j x ∂ref):ℝ):ℂ))‖≤
      forceGapCost ν*ε^2*(1+1/ν)^2 :=
  site_gap_op hν he hs t u

variable {V E W D : Type*} [Fintype V] [DecidableEq V] [Fintype E]
  [Fintype W] [DecidableEq W] [Fintype D]

-- The two vertex sums and the occurrence sum regroup exactly.
example (p : Finpartition (univ : Finset α)) (A : Finset α) (c : α → Bool)
    (X : WickDiagram n M α V E) (ev : ∀ b ∈ p.parts,Even b.card) :
    (∑ f : V → Site n M,∑ z : α → Site n M,
      ((∏ v,X.weight v (f v))*(∏ e,X.matrix e (f (X.a e)) (f (X.d e))))*
      (∏ i,X.row i (f (X.r i)) (if c i then Sum.inr (z i) else Sum.inl (z i)))*
      ∏ b ∈ p.parts,(wickBlock law ref (fun i => siteField (c i) (z i)) A b:ℂ))=
    blockGraph (diagramStart p X.r X.a) (diagramEnd p X.r X.d) (diagramLeg p X.r X.a)
      (partitionMatrix p law ref A c X.matrix (X.column c))
      (fun i => physicalVertex law (diagramComponent p c i) (diagramWeight p X.weight i)) := by
  letI := gibbs_probability (n:=n) (M:=M) hν zero_le_one he
  exact site_partition_graph p law ref A c X.r X.a X.d X.weight X.matrix (X.column c) ev
end

section
open SlabHeat3D.EulerSum Finset
open scoped ComplexConjugate
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false

-- The constants precede the slab, coupling and both tests. There is
-- no hypothesis on a generated edge, a partition, or an output norm.
example (V E W D : Type*) [Fintype V] [DecidableEq V] [Fintype E]
    [Fintype W] [DecidableEq W] [Fintype D] (k l : ℕ) (ν L : ℝ) (hν : 0< ν) :
    ∃ C D' : ℝ,∀ (n M : ℕ) [NeZero M] (ε : ℝ) (he : 0≤ ε) (hs : 3*ε< ν^4)
      (X : WickDiagram n M (Fin k) V E) (Y : WickDiagram n M (Fin l) W D),
      X.admissible → Y.admissible → X.Bounded L → Y.Bounded L →
      let H := referenceGibbs (hartreeEnergyRoot n M hν zero_le_one he hs)
      let G := gibbs n M ν 1 ε
      let f := energyAppellTensor 1 H X.tensor
      let g := energyAppellTensor 1 H Y.tensor
      let cov := fun μ : Measure (Phase n M) =>
        (∫ x,conj (f x)*g x ∂μ)-conj (∫ x,f x ∂μ)*(∫ x,g x ∂μ)
      ‖cov G/(slabVolume n M:ℂ)‖≤ C ∧
      ‖(cov G-cov H)/(slabVolume n M:ℂ)‖≤ ε*D' := by
  let P := joinedEven (leftLabels (Fin k) (Fin l)) univ
  let c := fun p : Finpartition (univ : Finset (Fin k ⊕ Fin l)) =>
    diagramCost p ν 1 (fun _ : DiagramVertex p (V ⊕ W) => L)
      (fun _ : DiagramEdge p (E ⊕ D) => edgeCost ν L)
  refine ⟨∑ p ∈ P,∑ _ : Fin k ⊕ Fin l → Bool,c p,
    ∑ p ∈ P,∑ _ : Fin k ⊕ Fin l → Bool,
      ((Fintype.card (DiagramVertex p (V ⊕ W)):ℝ)+Fintype.card (DiagramEdge p (E ⊕ D)))*c p,?_⟩
  intro n M _ ε he hs X Y hx hy x y
  exact wick_covariance_bound X Y hν he hs hx hy x y
end

section
open SlabHeat3D.EulerSum Finset
open scoped ComplexConjugate Matrix
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

-- Check the actual bath average and physical basis columns, including
-- the order of the two indices on E(t).
example (n M k : ℕ) [NeZero M] {ν ε t : ℝ} (hν : 0< ν) (he : 0≤ ε)
    (hs : 3*ε< ν^4) (ht : 0≤ t) (V E : Type*) [Fintype V] [DecidableEq V] [Fintype E]
    (X : WickDiagram n M (Fin k) V E) (x : Phase n M) :
    let U := hartreeEnergyRoot n M hν zero_le_one he hs
    let H := referenceGibbs U
    (∫ w,energyAppellTensor 1 H X.tensor (referencePath U (x,w) t) ∂bathLaw M)=
      energyAppellTensor 1 H (fun a =>
        ∑ f : V → Site n M,((∏ v,X.weight v (f v))*
          (∏ e,X.matrix e (f (X.a e)) (f (X.d e))))*
          ∏ i,∑ j,X.row i (f (X.r i)) j*
            (energyChart 1 (hartreeState U U⁻¹ t (nativeColumn (a i))) j:ℂ)) x := by
  exact congrFun (diagram_transition hν he hs X ht) x

-- Each law uses its own means. Both times and all coefficients are
-- chosen after the constant, and neither sum needs a parity hypothesis.
example {ι κ : Type*} [Fintype ι] [Fintype κ] (a : ι → DiagramShape)
    (b : κ → DiagramShape) (ν L : ℝ) (hν : 0< ν) :
    ∃ C : ℝ,∀ (n M : ℕ) [NeZero M] (ε t u : ℝ) (he : 0≤ ε) (hs : 3*ε< ν^4)
      (X : ∀ i,(a i).Input n M) (Y : ∀ j,(b j).Input n M),
      0≤ t → 0≤ u → (∀ i,(X i).admissible) → (∀ j,(Y j).admissible) →
      (∀ i,(X i).Bounded L) → (∀ j,(Y j).Bounded L) →
      let U := hartreeEnergyRoot n M hν zero_le_one he hs
      let f := harmonicTransition U t (fun z => ∑ i,(X i).test U z)
      let g := harmonicTransition U u (fun z => ∑ j,(Y j).test U z)
      let cov := fun μ : Measure (Phase n M) =>
        (∫ x,conj (f x)*g x ∂μ)-conj (∫ x,f x ∂μ)*(∫ x,g x ∂μ)
      ‖(cov (gibbs n M ν 1 ε)-cov (referenceGibbs U))/(slabVolume n M:ℂ)‖≤ C*ε := by
  refine ⟨∑ i,∑ j,differenceBound (a i) (b j) ν L,?_⟩
  intro n M _ ε t u he hs X Y ht hu hx hy x y
  dsimp only
  rw [mul_comm _ ε]
  exact (sum_two_time_bound hν he hs a X b Y ht hu hx hy x y).2

-- Only the full input is odd. Recover the unsquared norm with one
-- volume divisor under the square root. Check force parity separately.
example {ι : Type*} [Fintype ι] (a : ι → DiagramShape) (ν L : ℝ) (hν : 0< ν) :
    ∃ C : ℝ,∀ (n M : ℕ) [NeZero M] (ε t : ℝ) (he : 0≤ ε) (hs : 3*ε< ν^4)
      (X : ∀ i,(a i).Input n M),
      0≤ t → (∀ i,(X i).admissible) → (∀ i,(X i).Bounded L) →
      let U := hartreeEnergyRoot n M hν zero_le_one he hs
      let Z := fun z => ∑ i,(X i).test U z
      let f := harmonicTransition U t Z
      let B := hartreePerturbation (hartreeProfile n M hν zero_le_one he hs)
      (∀ z,Z (slabReflection z)= -Z z) →
      MemLp f 2 (gibbs n M ν 1 ε) ∧
      Real.sqrt ((∫ z,‖f z‖^2 ∂gibbs n M ν 1 ε)/slabVolume n M)≤ C ∧
      (∀ z,B f (slabReflection z)= -B f z) := by
  refine ⟨Real.sqrt (∑ i,∑ j,covarianceBound (a i) (a j) ν L),?_⟩
  intro n M _ ε t he hs X ht hx x U Z f B odd
  obtain ⟨m,b⟩ := sum_transition_power hν he hs a X ht hx x odd
  exact ⟨m,Real.sqrt_le_sqrt b,sum_force_odd hν he hs a X ht odd⟩
end

section
open SlabHeat3D.EulerSum Finset
open scoped ComplexConjugate Matrix
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false

-- After all three contractions the original momentum edge still
-- joins its old vertex to the new site, even if the degree is zero.
example {n M k : ℕ} [NeZero M] {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E]
    {ν ε L : ℝ} (hν : 0< ν) (he : 0≤ ε) (hs : 3*ε< ν^4)
    (X : WickDiagram n M (Fin (k+4)) V E)
    (r : Fin (k+4)) (j : Fin (k+3)) (b : Fin (k+2)) (d : Fin (k+1))
    (ok : X.admissible) (bd : X.Bounded L) :
    let U := hartreeEnergyRoot n M hν zero_le_one he hs
    let Y := (((X.attachForce r).link j none U).link b none U).link d none U
    let e := some (some (some (none : Option E)))
    Y.a e=some (X.r r) ∧ Y.d e=none ∧
    (∀ i l,Y.matrix e i l=X.row r i (.inr l)) ∧
    Y.admissible ∧ Y.Bounded (linkCost ν (linkCost ν (linkCost ν L))) := by
  intro U Y e
  have t := (X.pending_force r ok)
  have u := WickDiagram.pending_link _ j none U (m:=2) t
  have v := WickDiagram.pending_link _ b none U (m:=1) u
  have w := WickDiagram.pending_link _ d none U (m:=0) v
  have a := WickDiagram.Bounded.link hν he hs (bd.attachForce r) j none
  have c := WickDiagram.Bounded.link hν he hs a b none
  exact ⟨rfl,rfl,fun _ _ => rfl,(Y.pending_zero none).mp w,
    WickDiagram.Bounded.link hν he hs c d none⟩

-- The generator has no extra epsilon. Check its sign before taking
-- norms, retaining each occurrence and all four multiplicities.
example {n M k : ℕ} [NeZero M] {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E]
    {ν ε : ℝ} (hν : 0< ν) (he : 0≤ ε) (hs : 3*ε< ν^4)
    (X : WickDiagram n M (Fin (k+1)) V E) (x : Phase n M) :
    let U := hartreeEnergyRoot n M hν zero_le_one he hs
    let c := hartreeProfile n M hν zero_le_one he hs
    let W := energyAppellTensor 1 (referenceGibbs U) X.tensor
    (-(∑ l,((3*c l*x.1 l-x.1 l^3:ℝ):ℂ)*fderiv ℝ W x (momentumDirection l))=
      ∑ r,(branch U (X.attachForce r) none 3 0 x+3*branch U (X.attachForce r) none 2 1 x+
        3*branch U (X.attachForce r) none 1 2 x+branch U (X.attachForce r) none 0 3 x)) := by
  refine (congrFun (force_expansion hν he hs X) x).trans ?_
  exact sum_congr rfl fun r _ =>
    congrFun (cubic_graph_expansion hν he hs (X.attachForce r) none) x

-- R14 (120) in the original measure and physical variables. Only
-- the total input is odd. Both norms and the covariance difference
-- share one constant fixed before any varying input.
example {ι : Type*} [Fintype ι] (a : ι → DiagramShape) (ν L : ℝ) (hν : 0< ν) :
    ∃ C : ℝ,∀ (n M : ℕ) [NeZero M] (ε t u : ℝ) (he : 0≤ ε) (hs : 3*ε< ν^4)
      (X : ∀ i,(a i).Input n M),
      0≤ t → 0≤ u → (∀ i,(X i).admissible) → (∀ i,(X i).Bounded L) →
      let U := hartreeEnergyRoot n M hν zero_le_one he hs
      let c := hartreeProfile n M hν zero_le_one he hs
      let H := referenceGibbs U
      let G := gibbs n M ν 1 ε
      let Z := fun x => ∑ i,energyAppellTensor 1 H (X i).tensor x
      let P := fun s x => ∫ w,Z (referencePath U (x,w) s) ∂bathLaw M
      let B := fun x => ∑ l,((3*c l*x.1 l-x.1 l^3:ℝ):ℂ)*
        fderiv ℝ (P t) x (momentumDirection l)
      let cov := fun μ : Measure (Phase n M) =>
        (∫ x,conj (P t x)*P u x ∂μ)-conj (∫ x,P t x ∂μ)*(∫ x,P u x ∂μ)
      (∀ x,Z (slabReflection x)= -Z x) →
      MemLp (P t) 2 G ∧ MemLp B 2 G ∧
      Real.sqrt ((∫ x,‖P t x‖^2 ∂G)/slabVolume n M)+
        Real.sqrt ((∫ x,‖B x‖^2 ∂G)/slabVolume n M)≤ C ∧
      ‖(cov G-cov H)/(slabVolume n M:ℂ)‖≤ C*ε := by
  exact r14_120 a ν L hν
end

section
open SlabHeat3D.EulerSum Finset
open scoped ComplexConjugate Matrix
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false

-- R14 §2 joins the same labels in order, also for an empty remainder.
example {n M k : ℕ} [NeZero M] {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] {L : ℝ}
    (X : WickDiagram n M (Fin (k+3)) V E) (v : V)
    (r : X.r 0=v ∧ X.r (Fin.succ 0)=v ∧ X.r (Fin.succ (Fin.succ 0))=v)
    (h : X.admissible) (b : X.Bounded L) :
    (∑ l,∑ a,‖X.afterThree.baseTensor v l a‖^2)≤
      SlabHeat3D.EulerSum.tailCost V E k L*(((n:ℝ)+1)*area M) :=
  three_tail_mass X v r h b

-- Read the actual average and the two uncentered squares before
-- imposing any condition on the three rows.
example {ι : Type*} [Fintype ι] (a : ι → DiagramShape) (ν L : ℝ) (hν : 0< ν) :
    ∃ C : ℝ,0≤ C ∧ ∀ (n M : ℕ) [NeZero M] (ε T ξ R : ℝ)
      (he : 0≤ ε) (hs : 3*ε< ν^4) (X : ∀ i,(a i).Input n M),
      0< n → 0< R → R≤ T → (∀ i,(X i).admissible) → (∀ i,(X i).Bounded L) →
      let W := hartreeEnergyRoot n M hν zero_le_one he hs
      let Z := diagramSum a X W
      let Y := fun x => (∫ t in (0:ℝ)..R,harmonicTransition W t Z x)/(R:ℂ)
      let r := sourceRead (n:=n) (M:=M) ν 1 ε T ξ
      (∀ x,Z (slabReflection x)= -Z x) →
      MemLp Y 2 (gibbs n M ν 1 ε) ∧
      ‖r Z-r Y‖≤ R*((2*Real.sqrt (1/((n:ℝ)+1))+
        (|ξ|+ε)*Real.sqrt (T/((n:ℝ)+1)))*C) ∧
      |(∫ x,‖Y x‖^2 ∂gibbs n M ν 1 ε)/slabVolume n M-
        (∫ x,‖Y x‖^2 ∂referenceGibbs W)/slabVolume n M|≤ C*ε :=
  r14_short_average a ν L hν

-- In (121) the smallness threshold supplies the Hartree inequality.
-- Expand both the source and the momentum-reversed volume pairing.
example {ι : Type*} [Fintype ι] (a : ι → DiagramShape) (ν L β A : ℝ)
    (hν : 0< ν) (hb : 0≤ β) (ha : 0≤ A) :
    ∃ E K : ℝ,0< E ∧ 0≤ K ∧
    ∀ (n M : ℕ) [NeZero M] (ε ξ R : ℝ) (he : 0≤ ε), ε≤ E →
    ∃ hs : 3*ε< ν^4, ∀ X : ∀ i,(a i).withThree.Input n M,
      0< n → (n:ℝ)≤ A*M → 1≤ R → R≤ β*n →
      (∀ i,∃ v,(X i).threePositions v) →
      (∀ i,(X i).admissible) → (∀ i,(X i).Bounded L) →
      let W := hartreeEnergyRoot n M hν zero_le_one he hs
      let Z := fun x => ∑ i,(X i).test W x
      (∀ x,Z (slabReflection x)= -Z x) →
      ‖(∫ x,(∫ t in Ioc (0:ℝ) (β*n),(trueSource ν 1 ε t x:ℂ)*portPhase ξ t)*
        Z (momentumReverse x) ∂gibbs n M ν 1 ε)/((((n:ℝ)+1)*area M:ℝ):ℂ)‖≤
        K*((Real.sqrt R)⁻¹+Real.sqrt ε+R*(ε+Real.sqrt (1/((n:ℝ)+1))+|ξ|)) := by
  obtain ⟨E,K,ep,es,kp,b⟩ := r14_121_positions a ν L β A hν hb ha
  refine ⟨E,K,ep,kp,?_⟩
  intro n M _ ε ξ R he small
  have hs : 3*ε< ν^4 := by linarith
  exact ⟨hs,b n M ε ξ R he small hs⟩

end

section
open SlabHeat3D.EulerSum SlabHeat3D.PacketTopology Finset Filter
open scoped Topology SchwartzMap
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false

-- The momentum edge and last row use the same i. The coefficient is
-- +6, with three physical position deltas and no conjugation.
example {n M : ℕ} [NeZero M] (d : Site n M → ℂ)
    (A : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℂ)
    (v : Fin 4 → SlabCoord (Site n M)) :
    (graph42 d A).tensor v=∑ i,∑ l,6*d i*A (.inl i) (.inr l)*
      ((if Sum.inl l=v 0 then (1:ℂ) else 0)*(if Sum.inl l=v 1 then 1 else 0)*
        (if Sum.inl l=v 2 then 1 else 0)*A (.inl i) (v 3)) := by
  simpa only [WickDiagram.right_one,mul_one,Matrix.one_apply] using graph42_tensor d A 1 v

-- Expand the change in the original (119) scalar to the (122) time
-- integral, subtracting just the second projection of the fourth input.
example {n M : ℕ} [NeZero M] {ν ε T : ℝ} (p : 0< ν) (he : 0≤ ε) (s : 3*ε< ν^4)
    (hn : 0< n) (ht : 0≤ T) (ξ : ℝ)
    (A : SlabCoord (Site n M) → SlabCoord (Site n M) → ℂ) (sym : ∀ i j,A i j=A j i) :
    let W := hartreeEnergyRoot n M p zero_le_one he s
    let c := hartreeProfile n M p zero_le_one he s
    let d := forceDiagonal W (fourthWick W A)
    let Y := returnClock W c T ξ (fourthInput W A)-
      fourthWick W (integratedHessian (Ioc 0 T) (fourthOutput W A) ξ)
    let r := sourceRead (n:=n) (M:=M) ν 1 ε T ξ
    let f := fun t => portPhase ξ t*r (fourthInput W (transportedHessian W (returnInputMatrix W d) t))
    IntegrableOn f (Ioc 0 T) ∧
      r (highReturn W c A T ξ)-r Y=(∫ t in Ioc 0 T,f t) := by
  intro W c d Y r f
  exact ⟨(output42_integral p he s d T ξ (oscillatory_reads p he hn ht ξ)).1,
    projected_remove42 p he s sym hn ht ξ⟩

variable {ν ℓ L R : ℝ} {m : ℕ → ℕ} [∀ n,NeZero (m n)] {e : ℕ → ℝ}
  (p : 0< ν) (he : ∀ n,0≤ e n)
  (scale : Tendsto (fun n : ℕ => (n:ℝ)*e n^2) atTop (𝓝 ℓ))
  (hr : 0≤ R) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ R*m n)
include p he scale hr aspect

-- Check both physical statements without assuming a decay estimate,
-- an averaging window, any matrix bound, or frequency domination.
example {α δ : ℝ} (ha : 0< α) (hd : 0< δ) (hl : δ≤ L) :
    let F := fun (n : ℕ) (η : ℝ) =>
      if s : 3*e n< ν^4 then
        let W := hartreeEnergyRoot n (m n) p zero_le_one (he n) s
        let d := forceDiagonal W (fourthWick W (faceHessian W (η/n)))
        ∫ t in Ioc 0 (L*n),portPhase (η/n) t*
          sourceRead ν 1 (e n) (L*n) (η/n) (output42 W d t)
      else 0
    let b := fun n => faceAngularDensity n (α*e n^2) δ L
    (∀ η,Tendsto (fun n => F n η) atTop (𝓝 0)) ∧
      (∃ D : ℝ,0≤ D ∧ ∀ᶠ n in atTop,∀ η,‖F n η‖≤ D*(1+|η|)) ∧
      (∀ᶠ n in atTop,Integrable (fun η => b n η*F n η)) ∧
      Tendsto (fun n => ∫ η,‖b n η*F n η‖) atTop (𝓝 0) :=
  r14_122_face p he scale hr aspect ha hd hl

example (hl : 0≤ L) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    {f : PacketPoint → ℂ} (c : Continuous f) (β : 𝓢(ℝ,ℂ)) :
    let F := fun (n : ℕ) (η : ℝ) =>
      if s : 3*e n< ν^4 then
        let W := hartreeEnergyRoot n (m n) p zero_le_one (he n) s
        let Q := packetHessian (M:=m n) (wrappedWindow g n) f
        let d := forceDiagonal W (fourthWick W (bulkHessian W Q L (η/n)))
        ∫ t in Ioc 0 (L*n),portPhase (η/n) t*
          sourceRead ν 1 (e n) (L*n) (η/n) (output42 W d t)
      else 0
    (∀ η,Tendsto (fun n => F n η) atTop (𝓝 0)) ∧
      (∃ D : ℝ,0≤ D ∧ ∀ᶠ n in atTop,∀ η,‖F n η‖≤ D*(1+|η|)) ∧
      (∀ᶠ n in atTop,Integrable (fun η => β η*F n η)) ∧
      Tendsto (fun n => ∫ η,‖β η*F n η‖) atTop (𝓝 0) :=
  r14_122_packet p he scale hr aspect hl g hg c β

end

section
open SlabHeat3D.EulerSum SlabHeat3D.PacketTopology Finset
open scoped Matrix
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
variable {n M : ℕ} [NeZero M] {ν ε : ℝ} (hν : 0< ν) (he : 0≤ ε) (hs : 3*ε< ν^4)
local notation "S" => Site n M
local notation "J" => SlabCoord S
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs
local notation "H" => referenceGibbs U
local notation "C₀" => hartreeProfile n M hν zero_le_one he hs

-- R14 (123) in physical coordinates, including both covariance
-- blocks and the two uncontracted labels in their original order.
example (A : J → J → ℂ) (t : ℝ) (b : Fin 4 → J) :
    let R := fun (j : Fin 4) (i : S) =>
      (if j=3 then A (.inr i) ᵥ* complexChart U
       else (1 : Matrix J J ℂ) (.inl i)) ᵥ* physicalEvolution U t
    slots44 U A t 1 b=3*∑ v : Fin 4,∑ w : Fin 3,∑ i,∑ l,
      R v i (.inr l)*
        ((∑ j,R (pairedTail v w) i (.inl j)*(siteMoment H false false j l:ℂ))+
          ∑ j,R (pairedTail v w) i (.inr j)*(siteMoment H true false j l:ℂ))*
        ((if Sum.inl l=b 0 then (1:ℂ) else 0)*(if Sum.inl l=b 1 then (1:ℂ) else 0)*
          R (pairedTail v (pairedTail w 0)) i (b 2)*R (pairedTail v (pairedTail w 1)) i (b 3)) := by
  dsimp only
  simp only [slots44,Pi.smul_apply,smul_eq_mul,sum_apply,graph44_tensor hν he hs,
    contraction44,native44_rows hν he hs,Matrix.vecMul_one,Matrix.one_apply]

example (A : J → J → ℂ) {t : ℝ} (ht : 0≤ t) (L : ComplexSlots J 4) :
    hartreePerturbation C₀ (harmonicTransition U t (fourthInput U A))-
      energyAppellTensor 1 H (slots44 U A t 1) ∈ orthogonalTests H (energyAppellTensor U H L) :=
  output44_normal hν he hs A ht L

example {A : J → J → ℂ} (sym : ∀ i j,A i j=A j i)
    (odd : ∀ i j,A (packetMirror i) (packetMirror j)= -A i j) (T ξ : ℝ) :
    fromFourth U C₀ A T ξ=
      energyAppellTensor U H (fun b => ∫ t in Ioc 0 T,
        portPhase ξ t*slots44 U A t (complexChart U⁻¹) b)+
      energyAppellTensor U H (returnSixSlots U A T ξ) :=
  from_fourth_split hν he hs sym odd T ξ

example {A : J → J → ℂ} (sym : ∀ i j,A i j=A j i)
    (odd : ∀ i j,A (packetMirror i) (packetMirror j)= -A i j)
    (hn : 0< n) {T : ℝ} (ht : 0≤ T) (ξ : ℝ) :
    projectedSourceRead U C₀ ν ε T ξ A=
      read42 U ν ε T ξ (forceDiagonal U (fourthWick U A))+
      (∫ t in Ioc 0 T,portPhase ξ t*sourceRead ν 1 ε T ξ
        (energyAppellTensor 1 H (slots44 U A t 1)))+
      sourceRead ν 1 ε T ξ (energyAppellTensor U H (returnSixSlots U A T ξ)) :=
  projected_source_split hν he hs sym odd hn ht ξ
end

section
open SlabHeat3D.EulerSum SlabHeat3D.PacketTopology Finset Filter
open scoped Matrix Topology SchwartzMap
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
variable {n M : ℕ} [NeZero M] {ν ε : ℝ} (hν : 0< ν) (he : 0≤ ε) (hs : 3*ε< ν^4)
local notation "S" => Site n M
local notation "J" => SlabCoord S
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs
local notation "H" => referenceGibbs U
local notation "V" => slabVolume n M

-- The physical volume divides the square error only once. All ordered
-- choices and the factor 3 of (123) are included in physical44.
example {A B : Fin 4 → S → J → ℂ} {Q Z : S → J → ℂ} {K d : ℝ}
    (a : ∀ j,RowHSApprox V (A j) (B j) K d) (c : RowHSApprox V Q Z K d) :
    (Real.sqrt V)⁻¹*Real.sqrt (∑ b,‖physical44 A Q b-physical44 B Z b‖^2)≤180*K^4*d :=
  physical44_gap a c

example (i : S) (b : J) :
    cov44 U i b=nativeTwoTime U (physicalHartree n M hν zero_le_one he hs)⁻¹ 0 (.inl i) b :=
  congrFun (congrFun (cov44_zero hν he hs) i) b

example {A : J → J → ℂ} (odd : ∀ i j,A (packetMirror i) (packetMirror j)= -A i j)
    (t : ℝ) {R : Fin 4 → S → J → ℂ} {Q : S → J → ℂ} {K d : ℝ}
    (a : ∀ j,RowHSApprox V (native44 U A t j) (R j) K d)
    (b : RowHSApprox V (cov44 U) Q K d) :
    let g := energyAppellTensor 1 H ((1/2:ℂ) •
      (physical44 R Q-physical44 R Q ∘ flip44))
    slabPower H (output44 U A t-g)≤24*((1+1/ν)^4*(180*K^4*d))^2 ∧
    slabPower (gibbs n M ν 1 ε) (output44 U A t-g)≤
      24*((1+1/ν)^4*(180*K^4*d))^2+ε*comparison44 ν (approx44Cost K) DifferenceLabels44 := by
  simpa only [trueError44,harmonicError44,show (Nat.factorial 4:ℝ)=24 by norm_num [Nat.factorial]]
    using approximation44_power hν he hs odd t a b

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)] {e : ℕ → ℝ} (a : ∀ n,0≤ e n)
    {ℓ B : ℝ} (scale : Tendsto (fun n : ℕ => (n:ℝ)*e n^2) atTop (𝓝 ℓ))
local notation "Iₙ" => fun n => Site n (m n)
local notation "Jₙ" => fun n => SlabCoord (Iₙ n)
local notation "W" => fun n (s : 3*e n< ν^4) => hartreeEnergyRoot n (m n) hν zero_le_one (a n) s

-- In the face read the shifts precede the size threshold and the
-- source still runs to Bn. Each physical column has a finite expansion.
example (hb : 0≤ B) (hl : 0<ℓ) (hm : Tendsto m atTop atTop) (η t : ℝ) (ht : 0≤ t)
    (r : ℝ) (hr : 0< r) :
    ∃ (R : ∀ n,Fin 4 → Iₙ n → Jₙ n → ℂ) (Q : ∀ n,Iₙ n → Jₙ n → ℂ),
      (∀ j,∃ f,HasShortRows (m:=m) (fun n => R n j) f) ∧ (∃ f,HasShortRows Q f) ∧
      ∀ᶠ n in atTop,∃ s : 3*e n< ν^4,
        ‖sourceRead ν 1 (e n) (B*n) (η/n) (output44 (W n s) (faceHessian (W n s) (η/n)) t)-
          sourceRead ν 1 (e n) (B*n) (η/n) (approximation44 (W n s) (R n) (Q n))‖< r := by
  obtain ⟨_,_,_,h⟩ := fixed44_face hν a scale hb hl hm η
  obtain ⟨R,Q,g,v⟩ := h t ht r hr
  refine ⟨R,Q,g.1,g.2,?_⟩
  filter_upwards [v] with n b
  obtain ⟨s,u⟩ := b
  exact ⟨s,u.2.2.2.2⟩

example (hb : 0≤ B) {D : ℝ} (hd : 0≤ D)
    (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ D*m n)
    (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1) (f : C(PacketPoint,ℂ)) (hf : MirrorOddSymbol f)
    (η : ℝ) :
    FixedApprox44 (m:=m) hν a B η (fun n W' => Matrix.of
      (bulkHessian W' (packetHessian (wrappedWindow g n) f) B (η/n))) :=
  fixed44_packet hν a scale hb hd aspect g hg f hf η

example (hb : 0≤ B) (hl : 0<ℓ) (hm : Tendsto m atTop atTop) (η : ℝ) :
    ∃ C : ℝ,∀ᶠ n in atTop,∃ s : 3*e n< ν^4,∀ t,0≤ t →
      ‖sourceRead ν 1 (e n) (B*n) (η/n)
        (output44 (W n s) (faceHessian (W n s) (η/n)) t)‖≤ C := by
  obtain ⟨K,_,h,_⟩ := fixed44_face hν a scale hb hl hm η
  exact ⟨domination44 ν B K,h⟩
end

section
open SlabHeat3D.EulerSum SlabHeat3D.PacketTopology Finset Filter
open scoped Matrix Topology SchwartzMap
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
variable {n M : ℕ} [NeZero M] {ν ε : ℝ} (hν : 0< ν) (he : 0≤ ε) (hs : 3*ε< ν^4)
local notation "S" => Site n M
local notation "J" => SlabCoord S
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs
local notation "H" => referenceGibbs U
local notation "V" => slabVolume n M


-- The seam is charged in the normalized rectangular HS norm.
example (r : ℕ) {K : ℝ} (hk : 0≤ K) {A : S → J → ℂ} (h : ReturnFrame A K) :
    (Real.sqrt V)⁻¹*rowHS (A-cut44 r A)≤
      Real.sqrt (2*r*(1/((n:ℝ)+1)+2/(M:ℝ))*K^2) :=
  cut44_gap hk h r

example (d : Pattern44) {r : ℕ} (u : ∀ j,radius44 (d.step j)≤ r)
    (s : Bool) (i : S) (h : (d.graph r s).weight () i≠0) (j : Fin 4) :
    lift44 (i+wrapStep n M (d.step j))=lift44 i+d.step j :=
  d.actual u s i h j

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)] {e : ℕ → ℝ} (a : ∀ n,0≤ e n)
    {ℓ B : ℝ} (scale : Tendsto (fun n : ℕ => (n:ℝ)*e n^2) atTop (𝓝 ℓ))
local notation "Iₙ" => fun n => Site n (m n)
local notation "Jₙ" => fun n => SlabCoord (Iₙ n)
local notation "W" => fun n (s : 3*e n< ν^4) => hartreeEnergyRoot n (m n) hν zero_le_one (a n) s


-- The diagram list, shifts and bound precede the size threshold. The
-- whole real-source read uses Bn while the test is evaluated at t.
example (hb : 0≤ B) (hl : 0<ℓ) (hm : Tendsto m atTop atTop) (η t : ℝ) (ht : 0≤ t)
    (δ : ℝ) (hd : 0< δ) :
    ∃ (ι : Type) (_ : Fintype ι) (u : ι → Pattern44) (r : ℕ) (K : ℝ),
      PatternFamily44 u r K ∧ ∀ᶠ n in atTop,∃ s : 3*e n< ν^4,
        let Z := localSum44 u r (W n s)
        (∀ x,Z (slabReflection x)= -Z x) ∧
        ‖sourceRead ν 1 (e n) (B*n) (η/n) (output44 (W n s) (faceHessian (W n s) (η/n)) t)-
          sourceRead ν 1 (e n) (B*n) (η/n) Z‖< δ := by
  obtain ⟨ι,k,u,r,K,b,w⟩ := local44_face hν a scale hb hl hm η t ht δ hd
  refine ⟨ι,k,u,r,K,b,?_⟩
  filter_upwards [w] with n g
  obtain ⟨s,o,_,_,h⟩ := g
  exact ⟨s,o,h⟩

example (hb : 0≤ B) {D : ℝ} (hd : 0≤ D)
    (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ D*m n)
    (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1) (f : C(PacketPoint,ℂ)) (hf : MirrorOddSymbol f)
    (η : ℝ) :
    LocalApprox44 (m:=m) hν a B η (fun n rootMatrix => Matrix.of
      (bulkHessian rootMatrix (packetHessian (wrappedWindow g n) f) B (η/n))) :=
  local44_packet hν a scale hb hd aspect g hg f hf η

-- Conditional on the remaining square estimate, the outer cutoff L
-- is fixed independently of the original terminal time Bn.
example (hb : 0< B) (hl : 0<ℓ) (hm : Tendsto m atTop atTop)
    (mean : ∀ {ι : Type} [Fintype ι] (u : ι → Pattern44) (r : ℕ) (K : ℝ),
      PatternFamily44 u r K → ∃ D : ℝ,0≤ D ∧ ∀ᶠ n in atTop,∀ (s : 3*e n< ν^4) (R : ℝ),
        1≤ R → R≤ B*n → slabPower (referenceGibbs (W n s))
          (harmonicMean (W n s) R (localSum44 u r (W n s)))≤ D/R)
    (η L : ℝ) :
    Tendsto (fun n => ∫ t in Ioc 0 L,if s : 3*e n< ν^4 then
      portPhase (η/n) t*sourceRead ν 1 (e n) (B*n) (η/n)
        (output44 (W n s) (faceHessian (W n s) (η/n)) t) else 0) atTop (𝓝 0) :=
  face44_window_of_mean hν a scale hb hl hm mean η L
end

section
open SlabHeat3D.EulerSum SlabHeat3D.PacketTopology Finset Filter
open scoped Matrix Topology SchwartzMap
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
variable {n M : ℕ} [NeZero M] {ν ε : ℝ} (hν : 0< ν) (he : 0≤ ε) (hs : 3*ε< ν^4)
local notation "S" => Site n M
local notation "J" => SlabCoord S
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs
local notation "H" => referenceGibbs U
local notation "V" => slabVolume n M



-- Actual momentum covariance on the original lag interval.
example {C t : ℝ} (hc : 0≤ C) (ht : 0≤ t)
    (decay : ∀ u ∈ Icc (0:ℝ) t,positionMaximum U U⁻¹ u≤ C*(1+u)^(-((7:ℝ)/6)))
    (i j : S) :
    |siteReadingRow U⁻¹ true i ⬝ᵥ oneCoefficientFlow U t (siteReadingRow U⁻¹ true j)|≤
      momentumCost44 ν C*(1+t)^(-((175:ℝ)/162)) :=
  momentum_decay44 hν he hs hc ht decay i j

-- All four components with the signs for the backward lag.
example (t : ℝ) (i j : S) :
    let f := backwardReading U t (energyPositionRow U⁻¹ i) (energyPositionRow U⁻¹ j)
    forward44 U t false false i j=f 0 ∧
    forward44 U t true false i j=deriv f 0 ∧
    forward44 U t false true i j= -deriv f 0 ∧
    forward44 U t true true i j= -iteratedDeriv 2 f 0 :=
  mixed_derivatives44 hν he hs t i j

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)] {e : ℕ → ℝ} (a : ∀ n,0≤ e n)
    {ℓ B : ℝ} (scale : Tendsto (fun n : ℕ => (n:ℝ)*e n^2) atTop (𝓝 ℓ))
local notation "Iₙ" => fun n => Site n (m n)
local notation "Jₙ" => fun n => SlabCoord (Iₙ n)
local notation "W" => fun n (s : 3*e n< ν^4) => hartreeEnergyRoot n (m n) hν zero_le_one (a n) s



variable {A : ℝ} (ha : 0≤ A) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ A*m n)
include hν a scale ha aspect

-- The mixed mean is now a conclusion, including the uniform range of R.
example (hb : 0≤ B) {ι : Type} [Fintype ι] (u : ι → Pattern44) (r : ℕ) (K : ℝ)
    (b : PatternFamily44 u r K) :
    ∃ D : ℝ,0≤ D ∧ ∀ᶠ n in atTop,∀ (s : 3*e n< ν^4) (R : ℝ),
      1≤ R → R≤ B*n → slabPower (referenceGibbs (W n s))
        (harmonicMean (W n s) R (localSum44 u r (W n s)))≤ D/R :=
  r14_mean44 hν a scale ha aspect hb u r K b

-- Both original versions of (124) at fixed η,L. The source retains Bn.
example (hb : 0< B) (hl : 0<ℓ) (η L : ℝ) :
    Tendsto (fun n => ∫ t in Ioc 0 L,if s : 3*e n< ν^4 then
      portPhase (η/n) t*sourceRead ν 1 (e n) (B*n) (η/n)
        (output44 (W n s) (faceHessian (W n s) (η/n)) t) else 0) atTop (𝓝 0) :=
  (r14_124_face hν a scale ha aspect hb hl η L).1

example (hb : 0< B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (f : C(PacketPoint,ℂ)) (hf : MirrorOddSymbol f) (η L : ℝ) :
    Tendsto (fun n => ∫ t in Ioc 0 L,if s : 3*e n< ν^4 then
      portPhase (η/n) t*sourceRead ν 1 (e n) (B*n) (η/n)
        (output44 (W n s) (bulkHessian (W n s) (packetHessian (wrappedWindow g n) f) B (η/n)) t)
      else 0) atTop (𝓝 0) :=
  (r14_124_packet hν a scale ha aspect hb g hg f hf η L).1

-- The same cutoff inside the projected Wick tensor.
example (hb : 0< B) (hl : 0<ℓ) (η L : ℝ) :
    Tendsto (fun n => if s : 3*e n< ν^4 then
      sourceRead ν 1 (e n) (B*n) (η/n)
        (energyAppellTensor (W n s) (referenceGibbs (W n s))
          (integrated44 (W n s) (faceHessian (W n s) (η/n)) L (η/n))) else 0) atTop (𝓝 0) :=
  (r14_124_face hν a scale ha aspect hb hl η L).2
end

section
open SlabHeat3D.EulerSum SlabHeat3D.PacketTopology Finset Filter
open scoped Matrix Topology SchwartzMap
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
variable {n M : ℕ} [NeZero M] {ν ε : ℝ} (hν : 0< ν) (he : 0≤ ε) (hs : 3*ε< ν^4)
local notation "S" => Site n M
local notation "J" => SlabCoord S
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs
local notation "H" => referenceGibbs U
local notation "V" => slabVolume n M
local notation "D" => delta44 U ν ε
local notation "Quad" => J → J → ℂ

-- The cross trace uses the true and reference moments in physical coordinates.
example (x y : J) :
    D x y=((∫ z,energyLeg 1 x z*energyLeg 1 y z ∂gibbs n M ν 1 ε)-
      ∫ z,energyLeg 1 x z*energyLeg 1 y z ∂H : ℝ) := rfl

-- The long tensor is exactly the difference of the two original projections
-- after applying the inverse chart to each of the four ordered slots.
example (F : Quad) {L T : ℝ} (l : 0≤ L) (t : L≤ T) (ξ : ℝ) (a : Fin 4 → J) :
    integrated44 U F T ξ a-integrated44 U F L ξ a=
      ∑ b,(∏ i : Fin 4,(chartEntry U⁻¹ (b i) (a i):ℂ))*
        (∫ s in Ioc L T,portPhase ξ s*slots44 U F s 1 b) := by
  simpa only [Pi.sub_apply,tensorEntry,Complex.ofReal_prod,long44] using
    congrFun (long44_projection hν he hs F l t ξ) a

-- The diagonal of Δ enters both orders of the e,e exchange.
example (F : Quad) (t : ℝ) (x y : J) :
    let P := native44 U F t 0
    let Q := native44 U F t 3
    let b := fun R Z : S → J → ℂ => fun i =>
      ∑ l,D (.inl l) (.inl l)*(R i (.inr l)*rowJoin Z (cov44 U) i l+
        rowJoin R (cov44 U) i l*Z i (.inr l))
    sameTrace44 D false (slots44 U F t 1) x y=
      9*((∑ i,b P P i*P i x*Q i y)+∑ i,b P Q i*P i x*P i y) := by
  dsimp only
  rw [same44_native hν he hs,same44_positions,same44_positions]
  rfl

-- Formula (126) has a minus sign, and the derivative of the other pair
-- contains the transpose on the second drift factor.
example (F : Quad) (j k y z : Fin 4) (l : S) (t : ℝ) :
    rate44 U D F j k y z l t=
      -(∑ i,innerPair44 D (native44 U F t y) (native44 U F t z) i*
        deriv (fun s => rowJoin (native44 U F s j) (cov44 U) i l*
          rowJoin (native44 U F s k) (cov44 U) i l) t) :=
  r14_126 hν he hs D F j k y z l t

example (F : Quad) (j k : Fin 4) (i : S) (t : ℝ) :
    HasDerivAt (fun s => innerPair44 D (native44 U F s j) (native44 U F s k) i)
      (innerPair44 (drift44 U*Matrix.of D+Matrix.of D*(drift44 U)ᵀ)
        (native44 U F t j) (native44 U F t k) i) t :=
  innerPair44_deriv hν he hs (Matrix.of D) F j k i t

example (F : Quad) (x y : J) {L T : ℝ} (h : L≤ T) (ξ : ℝ) :
    let b := fun j k y z l =>
      let p := primitive44 U D F j k y z l
      portPhase ξ L*p L-portPhase ξ T*p T+
        (ξ:ℂ)*Complex.I*(∫ t in Ioc L T,portPhase ξ t*p t)+
        ∫ t in Ioc L T,portPhase ξ t*
          primitive44 U (driftPair44 U (Matrix.of D)) F j k y z l t
    (∑ a,∑ c,D a c*long44 U F L T ξ ![x,y,a,c])=
      9*((∑ l,pos44 l x*pos44 l y*b 0 0 0 3 l)+∑ l,pos44 l x*pos44 l y*b 0 3 0 0 l) :=
  r14_126_parts hν he hs F x y h ξ

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)] {e : ℕ → ℝ} (a : ∀ n,0≤ e n)
    {ℓ B : ℝ} (scale : Tendsto (fun n : ℕ => (n:ℝ)*e n^2) atTop (𝓝 ℓ))
local notation "Iₙ" => fun n => Site n (m n)
local notation "Jₙ" => fun n => SlabCoord (Iₙ n)
local notation "W" => fun n (s : 3*e n< ν^4) => hartreeEnergyRoot n (m n) hν zero_le_one (a n) s

variable {A : ℝ} (ha : 0≤ A) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ A*m n)
include hν a scale ha aspect

-- All four ordered cross pairs vanish at the original clock and volume.
example (hb : 0< B) (η L : ℝ) (l : 0≤ L) (u v : Bool) :
    Tendsto (fun n => if s : 3*e n< ν^4 then
      let X := long44 (W n s) (faceHessian (W n s) (η/n)) L (B*n) (η/n)
      (Real.sqrt (slabVolume n (m n)))⁻¹*cLength (fun p : Jₙ n × Jₙ n =>
        ∑ x,∑ y,delta44 (W n s) ν (e n) x y*
          X ![if u then p.1 else x,if u then x else p.1,if v then p.2 else y,if v then y else p.2])
      else 0) atTop (𝓝 0) :=
  (r14_125_cross_face hν a scale ha aspect hb).2 η L l u v

example (hb : 0< B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (f : C(PacketPoint,ℂ)) (hf : MirrorOddSymbol f) (η L : ℝ) (l : 0≤ L) (u v : Bool) :
    Tendsto (fun n => if s : 3*e n< ν^4 then
      let F := bulkHessian (W n s) (packetHessian (wrappedWindow g n) f) B (η/n)
      (Real.sqrt (slabVolume n (m n)))⁻¹*cLength (crossTrace44 (delta44 (W n s) ν (e n))
        u v (long44 (W n s) F L (B*n) (η/n))) else 0) atTop (𝓝 0) :=
  (r14_125_cross_packet hν a scale ha aspect hb g hg f hf).2 η L l u v
end

section
open SlabHeat3D.EulerSum SlabHeat3D.PacketTopology Finset Filter
open scoped Matrix Topology SchwartzMap
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
variable {n M : ℕ} [NeZero M] {ν ε : ℝ} (hν : 0< ν) (he : 0≤ ε) (hs : 3*ε< ν^4)
local notation "S" => Site n M
local notation "J" => SlabCoord S
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs
local notation "H" => referenceGibbs U
local notation "C" => hartreeProfile n M hν zero_le_one he hs
local notation "K" => physicalHartree n M hν zero_le_one he hs
local notation "F" => Matrix.of (fun i j : S =>
  ∫ x,centeredCubic C i x*Prod.fst x j ∂gibbs n M ν 1 ε)
local notation "B" => (Matrix.of (fun i j : S => K⁻¹ i j^3) : Matrix S S ℝ)
local notation "D" => (fun a b : J =>
  ((∫ x,energyLeg 1 a x*energyLeg 1 b x ∂gibbs n M ν 1 ε)-
    ∫ x,energyLeg 1 a x*energyLeg 1 b x ∂H : ℝ))

-- R11 (95) with the physical force moment, entrywise cube and signed coefficient.
example (hp : 0< ε) :
    ‖energyOp (fun (i j : S) => ((F i j/ε+6*(B*K⁻¹) i j:ℝ):ℂ))‖≤ ε*staticCost44 ν :=
  r11_95 (n:=n) (M:=M) hν he hs hp

-- R10 (84) in the four physical blocks, before scaling.
example (i j : S) :
    (D (.inl i) (.inl j):ℂ)=((-ε*(K⁻¹*F) i j:ℝ):ℂ) ∧
    (D (.inl i) (.inr j):ℂ)=0 ∧ (D (.inr i) (.inl j):ℂ)=0 ∧
    (D (.inr i) (.inr j):ℂ)=0 :=
  static44_blocks hν he hs i j

-- R14 (125), position block of the actual two-point difference divided by ε².
example (hp : 0< ε) :
    ‖energyOp (fun (i j : S) => (D (.inl i) (.inl j):ℂ)/(ε:ℂ)^2-
      ((6*(K⁻¹*(B*K⁻¹)) i j:ℝ):ℂ))‖≤(1/ν^2)*(ε*staticCost44 ν) :=
  r14_scaled_gap (n:=n) (M:=M) hν he hs hp
end

section
open SlabHeat3D.EulerSum Finset Filter
open scoped Topology
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
variable {n M : ℕ} [NeZero M] {ν ε : ℝ} (p : 0< ν) (a : 0≤ ε) (s : 3*ε< ν^4)
local notation "S" => Site n M
local notation "W" => hartreeEnergyRoot n M p zero_le_one a s
local notation "P" => barePeriodic ν n M
local notation "Vol" => slabVolume n M

-- The periodic inverse belongs only on the comparison side.
example (hp : 0< ε) :
    rowGap Vol (fun i j => delta44 W ν ε (.inl i) (.inl j)/(ε:ℂ)^2)
      (fun i j => ((6*(P⁻¹*((Matrix.of fun x y => P⁻¹ x y^3)*P⁻¹)) i j:ℝ):ℂ))≤
      (1/ν^2)*(ε*staticCost44 ν)+30*(1+1/ν^2)^4*
        ((1+1/ν^2)*((1+1/ν^2)*(3*ε*(1/ν^2)+2*Real.sqrt (1/((n:ℝ)+1))))) :=
  period44_position (n:=n) (M:=M) p a s hp

-- The finite displacement cutoff is independent of both periods.
example (hp : 0< ε) (k : ℕ) :
    rowGap Vol (fun i j => delta44 W ν ε (.inl i) (.inl j)/(ε:ℂ)^2)
      (positionLead44 (paths44 ν k))≤ periodError44 ν ε n+
        30*(2*(1+1/ν^2))^4*((6*(1/(ν^2+6)))^k*(1+1/ν^2)) :=
  period44_paths (n:=n) (M:=M) p a s hp k

-- The real scalar precedes the aspect ratio, coupling sequence and optical length.
example :
    ∃ d : ℝ,∀ (m : ℕ → ℕ) [∀ n,NeZero (m n)] (e : ℕ → ℝ) (h : ∀ n,0≤ e n)
      (ℓ A : ℝ),0<ℓ → 0≤ A → (∀ᶠ n : ℕ in atTop,(n:ℝ)≤ A*m n) →
      Tendsto (fun n : ℕ => (n:ℝ)*e n^2) atTop (𝓝 ℓ) →
      ∀ δ : ℝ,0< δ → ∀ᶠ n in atTop,∃ t : 3*e n< ν^4,
        (Real.sqrt (slabVolume n (m n)))⁻¹*cLength (fun i =>
          (((∫ x,energyLeg 1 (.inl i) x*energyLeg 1 (.inl i) x ∂gibbs n (m n) ν 1 (e n))-
            ∫ x,energyLeg 1 (.inl i) x*energyLeg 1 (.inl i) x
              ∂referenceGibbs (hartreeEnergyRoot n (m n) p zero_le_one (h n) t):ℝ):ℂ)/
            (e n:ℂ)^2-(d:ℂ))< δ :=
  r14_diagonal p

-- The replacement acts on the ordered tensor and is uniform in time and bounded input.
example :
    ∃ d : ℝ,∀ (m : ℕ → ℕ) [∀ n,NeZero (m n)] (e : ℕ → ℝ) (h : ∀ n,0≤ e n)
      (ℓ A b : ℝ),0<ℓ → 0≤ A → 0≤ b → (∀ᶠ n : ℕ in atTop,(n:ℝ)≤ A*m n) →
      Tendsto (fun n : ℕ => (n:ℝ)*e n^2) atTop (𝓝 ℓ) →
      ∀ δ : ℝ,0< δ → ∀ᶠ n in atTop,∃ t : 3*e n< ν^4,
        let R := hartreeEnergyRoot n (m n) p zero_le_one (h n) t
        ∀ X u,PairBound X b → 0≤ u →
          rowGap (slabVolume n (m n))
            (sameTrace44 (fun i j => delta44 R ν (e n) i j/(e n:ℂ)^2) false (slots44 R X u 1))
            (sameTrace44 (scalarPosition44 d) false (slots44 R X u 1))< δ :=
  r14_position_replacement p
end

section
open SlabHeat3D.EulerSum Finset Filter PacketTopology
open scoped Topology ComplexConjugate
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "V" => slabVolume n M

-- The frame resolution retains the full complex pair and counts both polarizations.
example {u : Fin (n+1) → ℂ} (hu : cMass u=1) (x y : J → ℂ) :
    (∫ q,packetRow u x q*conj (packetRow u y q) ∂packetMeasure n M)=∑ j,x j*conj (y j) :=
  opposite44_row hu x y

-- The bilinear pair has a transpose on R and an adjoint on the real propagation.
example (U : Matrix (Site n M) (Site n M) ℝ) (t : ℝ) (L R F : Matrix J J ℂ)
    (w : J → ℂ) (hw : ∀ i,‖w i‖≤1) :
    let E := evolutionMatrix U t
    ‖Matrix.trace (Eᴴ*Rᵀ*Matrix.diagonal w*L*E*F)/(V:ℂ)‖≤
      (∑ i,‖(L*E*F*(R*E)ᵀ) i i‖)/V :=
  opposite44_weight U t L R F w hw

-- Fixed translations in R11 (93)–(96), with no time or board regularity on w.
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
    (L : ι → SlabMode) (R : κ → SlabMode) (F : τ → SlabMode)

example {ν ℓ A : ℝ} (p : 0< ν) {m : ℕ → ℕ} [∀ k,NeZero (m k)]
    {e : ℕ → ℝ} (a : ∀ k,0≤ e k) (ha : 0≤ A)
    (aspect : ∀ᶠ k : ℕ in atTop,(k:ℝ)≤ A*m k)
    (scale : Tendsto (fun k : ℕ => (k:ℝ)*e k^2) atTop (𝓝 ℓ))
    (flip : ∀ x,slabSymbol F x false false=0 ∧ slabSymbol F x true true=0 ∧
      slabSymbol F x true false=slabSymbol F x false true) (B : ℝ) :
    ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) B),∀ δ : ℝ,0< δ → ∀ᶠ k in atTop,∃ h : 3*e k< ν^4,
      let E := evolutionMatrix (hartreeEnergyRoot k (m k) p zero_le_one (a k) h) (k*t)
      let X : Matrix (SlabCoord (Site k (m k))) (SlabCoord (Site k (m k))) ℂ := slabQuantize L
      let Y : Matrix (SlabCoord (Site k (m k))) (SlabCoord (Site k (m k))) ℂ := slabQuantize R
      let Z : Matrix (SlabCoord (Site k (m k))) (SlabCoord (Site k (m k))) ℂ := slabQuantize F
      (∑ i,‖(X*E*Z*(Y*E)ᵀ) i i‖)/slabVolume k (m k)< δ ∧
      ∀ w : SlabCoord (Site k (m k)) → ℂ,(∀ i,‖w i‖≤1) →
        ‖Matrix.trace (Eᴴ*Yᵀ*Matrix.diagonal w*X*E*Z)/(slabVolume k (m k):ℂ)‖< δ :=
  r14_opposite_translations L R F p a ha aspect scale flip B
end

section
open SlabHeat3D.EulerSum Finset Filter PacketTopology
open scoped Topology SchwartzMap
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
variable {n M : ℕ} [NeZero M] {ν ε : ℝ} (p : 0< ν) (a : 0≤ ε) (s : 3*ε< ν^4)
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "Mat" => Matrix J J ℂ

-- Both derivative placements together give one diagonal, with exactly
-- one inverse root in each off-diagonal block.
example (X Y : Mat) (i : S) :
    (∑ l,exchange44 (chartRows44 U X) (chartRows44 U Y) (cov44 U) i l)=
      (X*switch44 (complexChart U⁻¹)*Yᵀ) (.inl i) (.inl i) :=
  transfer44_exchange p a s X Y i

-- Check the two contracted slots against the original ordered tensor.
example (A : Mat) (L T ξ : ℝ) (i j : J) :
    sameTrace44 (delta44 U ν ε) false (long44 U A L T ξ) i j=
      ∫ t in Ioc L T,portPhase ξ t*
        (∑ x,∑ y,delta44 U ν ε x y*slots44 U A t 1 ![x,y,i,j]) := by
  simpa only [positionTrace44,sameTrace44,Bool.false_eq_true,if_false] using
    same44_integral p a s (delta44 U ν ε) A false i j L T ξ

-- The upper time is B n. Changing variables restores n ε².
example (A : Mat) (hp : 0< ε) {B L : ℝ} (l : 0≤ L) (b : 0≤ B) (η : ℝ) :
    (Real.sqrt (slabVolume n M))⁻¹*rowHS
      (sameTrace44 (delta44 U ν ε) false (long44 U A L (B*n) (η/n)))≤
      ((n:ℝ)*ε^2)*(∫ t in Ioc (0:ℝ) B,scaledRead44 U ν ε A (n*t)) :=
  transfer44_time p a s hp A l b _
end

section
open SlabHeat3D.EulerSum Filter PacketTopology
open scoped Topology SchwartzMap
set_option maxHeartbeats 2400000
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)] {ν ℓ B D : ℝ} (p : 0< ν)
    {ε : ℕ → ℝ} (a : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hd : 0≤ D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ D*m n) (hb : 0< B) (hl : 0<ℓ)
local notation "W" => fun n (s : 3*ε n< ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
include scale hd aspect hb hl

-- Both original inputs. Choose the domination threshold before η and L.
example :
    let X := fun n s (η : ℝ) => Matrix.of (faceHessian (W n s) (η/n))
    (∃ C : ℝ,0≤ C ∧ ∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,∀ η L : ℝ,0≤ L →
      positionLong44 (W n s) ν (ε n) (X n s η) L (B*n) (η/n)≤ C) ∧
    ∀ η L : ℝ,0≤ L → Tendsto (fun n => if s : 3*ε n< ν^4 then
      (Real.sqrt (slabVolume n (m n)))⁻¹*rowHS (sameTrace44 (delta44 (W n s) ν (ε n))
        false (long44 (W n s) (X n s η) L (B*n) (η/n))) else 0) atTop (𝓝 0) :=
  r14_125_position_face p a scale hd aspect hb hl

example (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1) (f : C(PacketPoint,ℂ)) (hf : MirrorOddSymbol f) :
    let X := fun n s (η : ℝ) => Matrix.of (bulkHessian (W n s) (packetHessian (wrappedWindow g n) f) B (η/n))
    (∃ C : ℝ,0≤ C ∧ ∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,∀ η L : ℝ,0≤ L →
      positionLong44 (W n s) ν (ε n) (X n s η) L (B*n) (η/n)≤ C) ∧
    ∀ η L : ℝ,0≤ L → Tendsto (fun n => if s : 3*ε n< ν^4 then
      (Real.sqrt (slabVolume n (m n)))⁻¹*rowHS (sameTrace44 (delta44 (W n s) ν (ε n))
        false (long44 (W n s) (X n s η) L (B*n) (η/n))) else 0) atTop (𝓝 0) :=
  r14_125_position_packet p a scale hd aspect hb hl g hg f hf
end

section
open SlabHeat3D.EulerSum Finset Filter PacketTopology
open scoped Topology SchwartzMap
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
variable {n M : ℕ} [NeZero M] {ν ε : ℝ} (p : 0< ν) (a : 0≤ ε) (s : 3*ε< ν^4)
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "Mat" => Matrix J J ℂ


-- Check the original ordering and the unscaled physical difference.
example (A : Mat) {K L T : ℝ} (k : 0≤ K) (h : PairBound A K) (l : 0≤ L) (b : 0≤ T) (ξ : ℝ) :
    (Real.sqrt (slabVolume n M))⁻¹*rowHS (fun x y => ∑ i,∑ j,
      delta44 U ν ε i j*long44 U A L T ξ ![x,y,i,j])≤18*T*ε^2*rateCost44 ν K :=
  remaining44_uniform p a s k h l b ξ

example (A : Mat) {K L T : ℝ} (k : 0≤ K) (h : PairBound A K) (l : 0≤ L) (b : L≤ T) (ξ : ℝ) :
    rowGap (slabVolume n M) (sameTrace44 (delta44 U ν ε) true (long44 U A L T ξ))
      (driftTrace44 U ν ε A L T ξ)≤ ε^2*(18*primitiveCost44 ν K*(2+|ξ| * T)) :=
  remaining44_gap p a s k h l b ξ

-- Keep the two matrix orders on the open slab.
example :
    let V := complexStiffness U
    let H := V*scaledPosition44 U ν ε*V
    complexChart U*driftPair44 U (scaledGap44 U ν ε)*(complexChart U)ᵀ=
      Matrix.fromBlocks 0 (-(H*V)) (-(V*H)) 0 :=
  energyPair44_blocks p a s

example (hp : 0< ε) (X Y : Mat) (i : S) :
    innerPair44 (driftPair44 U (Matrix.of (delta44 U ν ε))) (chartRows44 U X) (chartRows44 U Y) i=
      (ε:ℂ)^2*(X*energyPair44 U ν ε*Yᵀ) (.inl i) (.inl i) :=
  parts44_diagonal p a s hp X Y i
end

section
open SlabHeat3D.EulerSum Filter PacketTopology
open scoped Topology SchwartzMap
set_option maxHeartbeats 2400000
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)] {ν ℓ B D : ℝ} (p : 0< ν)
    {ε : ℕ → ℝ} (a : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hd : 0≤ D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ D*m n) (hb : 0< B)
local notation "W" => fun n (s : 3*ε n< ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
include scale hb

example :
    let X := fun n s (η : ℝ) => Matrix.of (faceHessian (W n s) (η/n))
    (∃ C : ℝ,0≤ C ∧ ∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,∀ η L : ℝ,0≤ L →
      size44 (sameTrace44 (delta44 (W n s) ν (ε n)) true
        (long44 (W n s) (X n s η) L (B*n) (η/n)))≤ C) ∧
    ∀ η L : ℝ,0≤ L → Tendsto (fun n => if s : 3*ε n< ν^4 then
      rowGap (slabVolume n (m n))
        (sameTrace44 (delta44 (W n s) ν (ε n)) true (long44 (W n s) (X n s η) L (B*n) (η/n)))
        (driftTrace44 (W n s) ν (ε n) (X n s η) L (B*n) (η/n)) else 0) atTop (𝓝 0) :=
  r14_126_bounds_face p a scale (m:=m) hb

include hd aspect
example (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1) (f : C(PacketPoint,ℂ)) (hf : MirrorOddSymbol f) :
    let X := fun n s (η : ℝ) => Matrix.of (bulkHessian (W n s) (packetHessian (wrappedWindow g n) f) B (η/n))
    (∃ C : ℝ,0≤ C ∧ ∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,∀ η L : ℝ,0≤ L →
      size44 (sameTrace44 (delta44 (W n s) ν (ε n)) true
        (long44 (W n s) (X n s η) L (B*n) (η/n)))≤ C) ∧
    ∀ η L : ℝ,0≤ L → Tendsto (fun n => if s : 3*ε n< ν^4 then
      rowGap (slabVolume n (m n))
        (sameTrace44 (delta44 (W n s) ν (ε n)) true (long44 (W n s) (X n s η) L (B*n) (η/n)))
        (driftTrace44 (W n s) ν (ε n) (X n s η) L (B*n) (η/n)) else 0) atTop (𝓝 0) :=
  r14_126_bounds_packet p a scale hd hb aspect g hg f hf
end

section
open SlabHeat3D.EulerSum Finset Filter PacketTopology
open scoped Topology SchwartzMap
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
variable {n M : ℕ} [NeZero M] {ν ε : ℝ} (p : 0< ν) (a : 0≤ ε) (s : 3*ε< ν^4)
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "Mat" => Matrix J J ℂ



-- Expand all six positions in the original ordered tensor.
example (D : J → J → ℂ) (T : ComplexSlots J 4) :
    let r := fun (f : J → J → J → J → Fin 4 → J) =>
      (Real.sqrt (slabVolume n M))⁻¹*cLength (fun i : J × J =>
        ∑ a,∑ b,D a b*T (f a b i.1 i.2))
    sixTraces44 D T=
      r (fun a b x y => ![a,x,b,y])+r (fun a b x y => ![a,x,y,b])+
      r (fun a b x y => ![x,a,b,y])+r (fun a b x y => ![x,a,y,b])+
      r (fun a b x y => ![a,b,x,y])+r (fun a b x y => ![x,y,a,b]) := by
  rfl

example (hp : 0< ε) {A : Mat} {B L K : ℝ} (k : 0≤ K) (h : PairBound A K)
    (b : 0≤ B) (l : 0≤ L) (ξ : ℝ) :
    size44 (driftTrace44 U ν ε A L (B*n) ξ)≤
      9*(((n:ℝ)*ε^2)*longRows44 ν K^4)*
        (mixedAverage44 U ν ε B (moveRows44 A)+mixedAverage44 U ν ε B (complexChart U⁻¹)) :=
  mixed44_drift p a s hp k h b l ξ
end

section
open SlabHeat3D.EulerSum Filter PacketTopology
open scoped Topology SchwartzMap
set_option maxHeartbeats 2400000
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)] {ν ℓ B D : ℝ} (p : 0< ν)
    {ε : ℕ → ℝ} (a : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hd : 0≤ D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ D*m n) (hb : 0< B)
local notation "W" => fun n (s : 3*ε n< ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s

include scale

-- The common symbol must exchange polarizations at every tolerance.
example (hl : 0<ℓ) (hm : Tendsto m atTop atTop) (s : ∀ n,3*ε n< ν^4) :
    ∃ K,0≤ K ∧ ∀ d : ℝ,0< d → ∃ (ι : Type) (_ : Fintype ι) (P : ι → SlabMode),
      swaps44 P ∧ ∀ᶠ n in atTop,RowHSApprox (slabVolume n (m n))
        (complexChart (W n (s n))*driftPair44 (W n (s n)) (scaledGap44 (W n (s n)) ν (ε n))*
          (complexChart (W n (s n)))ᵀ) (board44 P) K d :=
  mixed44_exchange p a s scale hl hm

include hd aspect hb
example (hl : 0<ℓ) :
    let X := fun n s (η : ℝ) => Matrix.of (faceHessian (W n s) (η/n))
    let r := fun n s (η L : ℝ) => sixTraces44 (delta44 (W n s) ν (ε n))
      (long44 (W n s) (X n s η) L (B*n) (η/n))
    (∃ C : ℝ,0≤ C ∧ ∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,∀ η L : ℝ,0≤ L → r n s η L≤ C) ∧
    ∀ η L : ℝ,0≤ L → Tendsto (fun n => if s : 3*ε n< ν^4 then r n s η L else 0) atTop (𝓝 0) :=
  r14_125_face p a scale hd aspect hb hl

example (hl : 0<ℓ) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1) (f : C(PacketPoint,ℂ)) (hf : MirrorOddSymbol f) :
    let X := fun n s (η : ℝ) => Matrix.of (bulkHessian (W n s) (packetHessian (wrappedWindow g n) f) B (η/n))
    let r := fun n s (η L : ℝ) => sixTraces44 (delta44 (W n s) ν (ε n))
      (long44 (W n s) (X n s η) L (B*n) (η/n))
    (∃ C : ℝ,0≤ C ∧ ∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,∀ η L : ℝ,0≤ L → r n s η L≤ C) ∧
    ∀ η L : ℝ,0≤ L → Tendsto (fun n => if s : 3*ε n< ν^4 then r n s η L else 0) atTop (𝓝 0) :=
  r14_125_packet p a scale hd aspect hb hl g hg f hf
end

section
open SlabHeat3D.EulerSum Finset Filter PacketTopology
open scoped Topology SchwartzMap
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
variable {n M : ℕ} [NeZero M] {ν ε : ℝ} (p : 0< ν) (a : 0≤ ε) (s : 3*ε< ν^4)
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "Mat" => Matrix J J ℂ
example (T : ComplexSlots J 4) :
    let f := energyAppellTensor 1 (referenceGibbs U) T
    Real.sqrt (testPower ν 1 ε (fun x => f x-(∫ y,f y ∂gibbs n M ν 1 ε)))≤
      wickBound44 ν*((Real.sqrt (slabVolume n M))⁻¹*cLength T+
        sixTraces44 (delta44 U ν ε) T) :=
  r12_103_fourth p a s T

example (A : J → J → ℂ) (L T ξ : ℝ) (x : Phase n M) :
    tailTest44 U A L T ξ x=∫ t in Ioc L T,portPhase ξ t*output44 U A t x :=
  tail44_integral p a s A L T ξ x
end

section
open SlabHeat3D.EulerSum Filter PacketTopology
open scoped Topology SchwartzMap
set_option maxHeartbeats 2400000
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)] {ν ℓ B D : ℝ} (p : 0< ν)
    {ε : ℕ → ℝ} (a : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hd : 0≤ D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ D*m n) (hb : 0< B)
local notation "W" => fun n (s : 3*ε n< ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s

include scale hd aspect hb

example (hl : 0<ℓ) :
    let X := fun n s (η : ℝ) => faceHessian (W n s) (η/n)
    let r := fun (η L : ℝ) n => if s : 3*ε n< ν^4 then
      Real.sqrt (testPower ν 1 (ε n) (tailTest44 (W n s) (X n s η) L (B*n) (η/n))) else 0
    let q := fun (η : ℝ) n => if s : 3*ε n< ν^4 then
      read44 (W n s) ν (ε n) (B*n) (η/n) (X n s η) else 0
    (∃ D : ℝ,0≤ D ∧ ∀ η L : ℝ,0≤ L → limsup (r η L) atTop≤ D*(1+L)^(-((1:ℝ)/13))) ∧
    (∃ C : ℝ,0≤ C ∧ ∀ᶠ n in atTop,∀ η,‖q η n‖≤ C) ∧
    ∀ η,Tendsto (q η) atTop (𝓝 0) :=
  ⟨(r14_127_face p a scale hd aspect hb hl).2,
    r14_read44_face p a scale hd aspect hb hl⟩

example (hl : 0<ℓ) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1) (f : C(PacketPoint,ℂ)) (hf : MirrorOddSymbol f) :
    let X := fun n s (η : ℝ) => bulkHessian (W n s) (packetHessian (wrappedWindow g n) f) B (η/n)
    let r := fun (η L : ℝ) n => if s : 3*ε n< ν^4 then
      Real.sqrt (testPower ν 1 (ε n) (tailTest44 (W n s) (X n s η) L (B*n) (η/n))) else 0
    let q := fun (η : ℝ) n => if s : 3*ε n< ν^4 then
      read44 (W n s) ν (ε n) (B*n) (η/n) (X n s η) else 0
    (∃ D : ℝ,0≤ D ∧ ∀ η L : ℝ,0≤ L → limsup (r η L) atTop≤ D*(1+L)^(-((1:ℝ)/13))) ∧
    (∃ C : ℝ,0≤ C ∧ ∀ᶠ n in atTop,∀ η,‖q η n‖≤ C) ∧
    ∀ η,Tendsto (q η) atTop (𝓝 0) :=
  ⟨(r14_127_packet p a scale hd aspect hb hl g hg f hf).2,
    r14_read44_packet p a scale hd aspect hb hl g hg f hf⟩
end

section
open SlabHeat3D.EulerSum Filter PacketTopology
open scoped Topology SchwartzMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
variable {n M : ℕ} [NeZero M] {ν ε : ℝ} (p : 0< ν) (a : 0≤ ε) (s : 3*ε< ν^4)
local notation "J" => SlabCoord (Site n M)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "H" => referenceGibbs U
local notation "c" => hartreeProfile n M p zero_le_one a s

-- Test the fourth normal equations against the original unprojected force.
example {A : J → J → ℂ} (h : ReturnInput A) (T ξ : ℝ) :
    let X := highReturn U c A T ξ-energyAppellTensor U H (returnSixSlots U A T ξ)
    (∃ K : ComplexSlots J 4,X=energyAppellTensor U H K) ∧
    ∀ L : ComplexSlots J 4,duhamelForce U c T ξ (fourthWick U A)-X ∈
      orthogonalTests H (energyAppellTensor U H L) :=
  fourth_part_spec p a s h
end

section
open SlabHeat3D.EulerSum Filter PacketTopology
open scoped Topology SchwartzMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)] {ν ℓ B D α δ : ℝ} (p : 0< ν)
    {ε : ℕ → ℝ} (a : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hd : 0≤ D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ D*m n)
    (hl : 0<ℓ) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (ha : 0< α) (d : 0< δ) (hB : δ≤ B)
local notation "W" => fun n (s : 3*ε n< ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
include scale hd aspect hl hg ha d hB

-- Expand both weights, the sign, n/N and the outside area conversion in (128).
example (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) :
    let q := fun (n : ℕ) (η : ℝ) => if s : 3*ε n< ν^4 then
      let V := W n s
      let F := faceAngularDensity n (α*ε n^2) δ B η • faceHessian V (η/n) +
        ((n:ℂ)/(n+1)) • (l.map fun u => β u η • bulkHessian V
          (packetHessian (wrappedWindow g n) (parityPolynomial u.poly)) B (η/n)).sum
      sourceRead ν 1 (ε n) (B*n) (η/n)
        (highReturn V (hartreeProfile n (m n) p zero_le_one (a n) s) F (B*n) (η/n)-
          energyAppellTensor V (referenceGibbs V) (returnSixSlots V F (B*n) (η/n)))
      else 0
    (∀ᶠ n in atTop,Integrable (q n)) ∧
    Tendsto (fun n => (ε n:ℂ)^2*((n:ℂ)+1)*(∫ η,q n η)) atTop (𝓝 0) :=
  r14_128 p a scale hd aspect hl g hg ha d hB β l

-- The surviving read uses the full time on the original combined input.
example :
    ∃ β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ), MatchesTime ℓ B β ∧
      let q := fun j (n : ℕ) (η : ℝ) => if s : 3*ε n< ν^4 then
        let V := W n s
        let F := totalInput V (wrappedWindow g n) (α*ε n^2) δ B η β (prescribedLists p ℓ α δ B j)
        sourceRead ν 1 (ε n) (B*n) (η/n)
          (energyAppellTensor V (referenceGibbs V) (returnSixSlots V F (B*n) (η/n)))
        else 0
      (∀ j,∀ᶠ n in atTop,Integrable (q j n)) ∧
      Tendsto (fun j => limsup (fun n => if s : 3*ε n< ν^4 then
        ‖middleReading (α*ε n^2) (δ*n) (B*n) (faceCorrelationGap (W n s) ν (ε n))-
          prescribedBathGap p ℓ α δ B-(ε n:ℂ)^2*((n:ℂ)+1)*(∫ η,q j n η)‖ else 0)
          atTop) atTop (𝓝 0) :=
  r14_sixth_middle p a scale hd aspect hl g hg ha d hB
end

section
open SlabHeat3D.EulerSum Filter PacketTopology
open scoped Topology SchwartzMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
variable {n M : ℕ} [NeZero M] {ν ε : ℝ} (p : 0< ν) (a : 0≤ ε) (s : 3*ε< ν^4)
local notation "J" => SlabCoord (Site n M)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "H" => referenceGibbs U
local notation "G" => gibbs n M ν 1 ε
open Finset

-- Fifteen choices of the external set at each of the two lower degrees.
example : Fintype.card (External148 4)=15 ∧ Fintype.card (External148 2)=15 := by
  simp [External148]
  decide

-- Expand a four-label block. Coordinates may coincide even though labels differ.
example (u : Fin 6 → J) :
    let b : Finset (Fin 6) := {0,1,2,3}
    let d := pair148 U G H u
    inside148 U G H u b=jointCumulant G (fun i x => energyChart U x (u i)) b+
      (d {0,1}*d {2,3}+d {0,2}*d {1,3}+d {0,3}*d {1,2}) := by
  intro b d
  have h : b.Nonempty := by decide +revert
  have e : (b.powersetCard 2).filter (b.min' h ∈ ·)={{0,1},{0,2},{0,3}} := by decide +revert
  rw [inside148,if_neg (by decide +revert : b.card≠2),dif_pos h,double148,e]
  rw [sum_insert (by decide),sum_insert (by decide),sum_singleton,
    show b \ {0,1}={2,3} by decide +revert,
    show b \ {0,2}={1,3} by decide +revert,
    show b \ {0,3}={1,2} by decide +revert]
  exact congrArg (_ + ·) (add_assoc _ _ _).symm

-- R17 (146) and (148) before the estimate in (154).
example {A : J → J → ℂ} (h : ReturnInput A) {L : ℝ} (l : 0≤ L) (T ξ : ℝ) :
    let K := ∫ t in Icc L T,portPhase ξ t • symSlots (labelledSixth U A t)
    energyAppellTensor U H K=energyAppellTensor U G K+
      energyAppellTensor U G (collect148 K (inside148 U G H) 4)+
      energyAppellTensor U G (collect148 K (inside148 U G H) 2) :=
  r17_148 p a s h l T ξ

example {A : J → J → ℂ} (h : ReturnInput A) (hn : 0< n)
    {L T : ℝ} (l : 0≤ L) (t : 0≤ T) (ξ : ℝ) :
    let K := cut148 U A L T ξ
    let R := sourceRead (n:=n) (M:=M) ν 1 ε T ξ
    R (energyAppellTensor U H K)=R (energyAppellTensor U G K)+
      (R (energyAppellTensor U G (collect148 K (inside148 U G H) 4))+
       R (energyAppellTensor U G (collect148 K (inside148 U G H) 2))) :=
  source148_change p a s h hn l t ξ
end

section
open SlabHeat3D.EulerSum Filter PacketTopology
open scoped Topology SchwartzMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)] {ν ℓ B D α δ : ℝ} (p : 0< ν)
    {ε : ℕ → ℝ} (a : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hd : 0≤ D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ D*m n)
    (hl : 0<ℓ) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (ha : 0< α) (d : 0< δ) (hB : δ≤ B)
local notation "W" => fun n (s : 3*ε n< ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
include scale hd aspect hl hg ha d hB


-- Keep the signed correction in the original iterated limit.
example :
    ∃ β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ), MatchesTime ℓ B β ∧
      Tendsto (fun j => limsup (fun n => if s : 3*ε n< ν^4 then
        let V := W n s
        let A := fun η => totalInput V (wrappedWindow g n) (α*ε n^2) δ B η β
          (prescribedLists p ℓ α δ B j)
        let J := signedTimeDensity p zero_le_one (a n) s (fun _ => 1)
          (fun η => halfSlots (A η)) (B*n)
        ‖middleReading (α*ε n^2) (δ*n) (B*n) (faceCorrelationGap V ν (ε n))-
          prescribedBathGap p ℓ α δ B-(ε n:ℂ)^2*((n:ℂ)+1)*
            ((∫ t in Icc 0 (B*n),J t)+
              ∫ η,correction148 V ν (ε n) (B*n) (η/n) (returnSixSlots V (A η) (B*n) (η/n)))‖
        else 0) atTop) atTop (𝓝 0) := by
  obtain ⟨β,inv,_,lim⟩ := r17_middle_expansion p a scale hd aspect hl g hg ha d hB
  exact ⟨β,inv,lim⟩
end

section
open SlabHeat3D.EulerSum Finset Matrix
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
variable {n M : ℕ} [NeZero M] {ν ε : ℝ} (p : 0< ν) (a : 0≤ ε) (s : 3*ε< ν^4)
local notation "S" => Site n M
local notation "J" => SlabCoord S
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "K" => physicalHartree n M p zero_le_one a s
local notation "G" => gibbs n M ν 1 ε
local notation "Δ" => gap149 U ν ε
local notation "B" => sym149 K Δ ε
local notation "R" => rem149 Δ

-- All four sites can agree. The three pairings still contribute separately.
example (hp : 0< ε) (l : S) :
    jointCumulant G (fun _ : Fin 4 => fun x => x.1 l) univ=
      (B*K⁻¹) l l-3*Δ l l*Δ l l := by
  have h := r17_149_cumulant p a s hp (b:=univ) (by decide)
    (Finset.mem_univ (0 : Fin 4)) (fun _ => siteLeg l) l (.inl l)
    (fun _ _ _ => site_leg_apply l) (fun _ => rfl)
  simp only [site_leg_apply,block149,Sum.elim_inl,Matrix.add_apply,rem149,Matrix.smul_apply,
    smul_eq_mul,diagonal_mul,diag_apply] at h
  rw [h]
  ring

example (hp : 0< ε) (l j : S) :
    jointCumulant G (fun r : Fin 4 => fun x => if r=0 then x.2 j else x.1 l) univ=0 := by
  let F := fun r : Fin 4 => if r=0 then energyLeg (1 : Matrix S S ℝ) (.inr j) else siteLeg l
  have h := r17_149_cumulant p a s hp (b:=univ) (by decide)
    (Finset.mem_univ (0 : Fin 4)) F l (.inr j)
    (by intro r _ ne x; simp [F,ne,site_leg_apply]) (by simp [F])
  have e (r : Fin 4) (x : Phase n M) : F r x=(if r=0 then x.2 j else x.1 l) := by
    by_cases z : r=0
    · simp only [F,if_pos z]; rfl
    · simp [F,z,site_leg_apply]
  simp_rw [e] at h
  exact h

example (hp : 0< ε) :
    Bᵀ=B ∧ ‖energyOp (fun i j => (B i j:ℂ))‖≤ symCost149 ν*ε ∧
    ‖energyOp (fun i j => (R i j:ℂ))‖≤3*gapCost149 ν^2*ε^4 :=
  ⟨sym149_transpose p a s,r17_149_norm p a s hp⟩

-- Read the two surviving rows on the same energy vector. Exchanging
-- the contracted labels preserves this weight, even when rows coincide.
example (hp : 0< ε) (A : J → J → ℂ) (t : ℝ) (i : S) (x : J → ℂ) :
    let f := fun v w : Fin 4 =>
      ∏ y ∈ (univ.erase v).erase w,fourLabelRows U A t i y ⬝ᵥ x
    (∑ v,∑ w ∈ univ.erase v,f v w*ordered150 U G A t i v w)=
      ∑ v,∑ w ∈ univ.filter (v < ·),f v w*
        (-deriv (primitive150 U K Δ ε A v w i) t+
          (error150 Δ (native44 U A t v) (native44 U A t w) i+
           error150 Δ (native44 U A t w) (native44 U A t v) i)) := by
  intro f
  apply r17_150_energy p a s hp A t i f
  intro v w
  have e : ((univ : Finset (Fin 4)).erase v).erase w=(univ.erase w).erase v := by
    ext y
    simp only [mem_erase]
    tauto
  unfold f
  rw [e]

example (hp : 0< ε) {A : J → J → ℂ} {d t : ℝ} (k : 0≤ d) (h : PairBound A d)
    (ht : 0≤ t) (v w : Fin 4) (i : S) :
    let L := longRows44 ν d
    let f := primitive150 U K Δ ε A v w i
    ‖f t‖+‖deriv f t‖≤ symCost149 ν*(L^4+2*L^3)*ε ∧
    ‖error150 Δ (native44 U A t v) (native44 U A t w) i‖≤3*gapCost149 ν^2*L^2*ε^4 :=
  r17_150_bounds p a s hp k h ht v w i
end

section
open SlabHeat3D.EulerSum Filter PacketTopology Finset
open scoped Topology SchwartzMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 8192
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0< ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n< ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
local notation "Kₙ" => fun n (s : 3*ε n< ν^4) => physicalHartree n (m n) p zero_le_one (a n) s
variable {B : ℝ}
variable {D : ℝ} (hd : 0≤ D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ D*m n)
variable (hl : 0<ℓ) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
variable {α δ : ℝ}
local notation "wₙ" => wrappedWindow g


example (hb : 0≤ B) :
    Result151 (m:=m) p a B (fun n _ V η => Matrix.of (faceHessian V (η/n))) :=
  r17_151_face p a scale hd aspect hl hb

example (hb : 0≤ B) (f : C(PacketPoint,ℂ)) (hf : MirrorOddSymbol f) :
    Result151 (m:=m) p a B (fun n _ V η => Matrix.of
      (bulkHessian V (packetHessian (wₙ n) f) B (η/n))) :=
  r17_151_packet p a scale hd aspect hl g hg hb f hf

variable (ha : 0< α) (d : 0< δ) (hb : δ≤ B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B)))

example (η : ℝ) :
    ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) B),∀ v w : Fin 4,v< w →
      Tendsto (fun n =>
        if s : 3*ε n< ν^4 then
          let V := W n s
          let A := Matrix.of (totalInput V (wₙ n) (α*ε n^2) δ B η β l)
          (∑ i,‖deriv (primitive150 V (Kₙ n s) (gap149 V ν (ε n)) (ε n)
            A v w i) (n*t)/(ε n:ℂ)‖^2)/slabVolume n (m n)
        else 0) atTop (𝓝 0) :=
  (r17_151 p a scale hd aspect hl g hg ha d hb β l).1 η

example :
    ∃ C : ℝ,0≤ C ∧ ∀ᶠ n in atTop,∀ η v w y z L,0≤ L →
      (if s : 3*ε n< ν^4 then
        let V := W n s
        let A := Matrix.of (totalInput V (wₙ n) (α*ε n^2) δ B η β l)
        size44 (main151 V (Kₙ n s) (gap149 V ν (ε n)) (ε n)
          A v w y z L (B*n) (η/n))
      else 0)≤ C*(ε n*n) :=
  (r17_151 p a scale hd aspect hl g hg ha d hb β l).2.1

example (η : ℝ) (v w : Fin 4) (lt : v< w) (y z : Fin 4)
    (L : ℕ → ℝ) (hL : ∀ n,0≤ L n) :
    Tendsto (fun n =>
      (if s : 3*ε n< ν^4 then
        let V := W n s
        let A := Matrix.of (totalInput V (wₙ n) (α*ε n^2) δ B η β l)
        size44 (fun b c => ∫ t in Icc (L n) (B*n),portPhase (η/n) t*
          ∑ i,(-deriv (primitive150 V (Kₙ n s) (gap149 V ν (ε n)) (ε n)
            A v w i) t)*(native44 V A t y i b*native44 V A t z i c))
      else 0)/(ε n*n)) atTop (𝓝 0) :=
  (r17_151 p a scale hd aspect hl g hg ha d hb β l).2.2 η v w lt y z L hL
end

section
open SlabHeat3D.EulerSum Filter PacketTopology Finset
open scoped Topology SchwartzMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 8192

section
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix J J ℂ
variable {ν ε : ℝ} (p : 0< ν) (a : 0≤ ε) (s : 3*ε< ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "K" => physicalHartree n M p zero_le_one a s
local notation "Δ" => gap149 U ν ε
variable (hp : 0< ε) (A : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℂ) {L T : ℝ} (l : 0≤ L) (u : L≤ T) (ξ : ℝ)
local notation "Q" => odd152 (collect152 fun v w y z => q152 U K Δ ε A v w y z L T ξ)
local notation "E" => odd152 (collect152 fun v w y z => error152 U K Δ ε A v w y z L T ξ)

include hp u in
example :
    (∑ j : Fin 4 × Fin 3,odd152 (term152 U (gibbs n M ν 1 ε) A L T ξ j.1
      (pairedTail j.1 j.2) (pairedTail j.1 (pairedTail j.2 0)) (pairedTail j.1 (pairedTail j.2 1))))=
    ((drift44 U)ᵀ*Q+Q*drift44 U)+((ξ:ℂ)*Complex.I) • Q+E :=
  r17_152_identity p a s hp A (L:=L) (T:=T) u ξ

include u in
example (v w y z : Fin 4) :
    Matrix.of (main151 U K Δ ε A v w y z L T ξ)=
      generator152 U (q152 U K Δ ε A v w y z L T ξ)+
      ((ξ:ℂ)*Complex.I) • q152 U K Δ ε A v w y z L T ξ+
      (point152 U A y z (coeff152 U K Δ ε A v w) ξ L-
       point152 U A y z (coeff152 U K Δ ε A v w) ξ T) :=
  parts152 p a s A v w y z (L:=L) (T:=T) u ξ

example (X : Mat) :
    fourthWick U (hessian152 U (odd152 X))=
      energyAppellTensor U (gibbs n M ν 1 ε) (halfSlots (hessian152 U (odd152 X))) :=
  center152 p a s X

include hp l u in
example {d : ℝ} (k : 0≤ d) (h : PairBound A d) :
    let b := 6*(2*(cost152 ν d*ε)+(T-L)*(remCost152 ν d*ε^4))
    PairBound Q (6*((T-L)*(cost152 ν d*ε))) ∧ size44 E≤ Real.sqrt 2*b ∧
    Real.sqrt (testPower ν 1 ε (wick152 U E))≤ polarSize ν (((1+1/ν)*(b+b))*(1+1/ν)) :=
  r17_152_bounds p a s hp (A:=A) (L:=L) (T:=T) k h l u ξ

include hp l u in
example (hn : 0< n) :
    let R := sourceRead (n:=n) (M:=M) ν 1 ε T ξ
    let F := wick152 U Q
    let Z := wick152 U E
    let H := hartreePerturbation (hartreeProfile n M p zero_le_one a s)
    let r := truePair (n:=n) (M:=M) ν 1 ε F
    R (wick152 U (same152 U (gibbs n M ν 1 ε) A L T ξ))=
      (portPhase ξ T*r T-r 0)/(slabVolume n M:ℂ)-
      (ε:ℂ)*R (H F)+R Z :=
  r17_152_source p a s hp hn A (L:=L) (T:=T) l u ξ
end

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0< ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n< ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
local notation "Kₙ" => fun n (s : 3*ε n< ν^4) => physicalHartree n (m n) p zero_le_one (a n) s
variable {B : ℝ}
variable {D : ℝ} (hd : 0≤ D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ D*m n)
variable (hl : 0<ℓ) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
variable {α δ : ℝ}
local notation "wₙ" => wrappedWindow g



example (hb : 0≤ B) :
    Result152 (m:=m) p a B (fun n _ V η => Matrix.of (faceHessian V (η/n))) :=
  r17_152_generator_face p a scale hd aspect hl hb

example (hb : 0≤ B) (f : C(PacketPoint,ℂ)) (hf : MirrorOddSymbol f) :
    Result152 (m:=m) p a B (fun n _ V η => Matrix.of
      (bulkHessian V (packetHessian (wₙ n) f) B (η/n))) :=
  r17_152_generator_packet p a scale hd aspect hl g hg hb f hf

example (ha : 0< α) (d : 0< δ) (hb : δ≤ B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B)))
    (η : ℝ) (L : ℕ → ℝ) (lo : ∀ n,0≤ L n) (hi : ∀ᶠ n in atTop,L n≤ B*n) :
    Tendsto (fun n =>
      (if s : 3*ε n< ν^4 then
        let V := W n s
        let A := Matrix.of (totalInput V (wₙ n) (α*ε n^2) δ B η β l)
        let X := odd152 (collect152 fun v w y z =>
          q152 V (Kₙ n s) (gap149 V ν (ε n)) (ε n) A v w y z (L n) (B*n) (η/n))
        size44 ((drift44 V)ᵀ*X+X*drift44 V)
      else 0)/(ε n*n)) atTop (𝓝 0) :=
  r17_152_generator p a scale hd aspect hl g hg ha d hb β l η L lo hi
end

section
open SlabHeat3D.EulerSum Filter PacketTopology Finset
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 3000000
variable {n M : ℕ} [NeZero M] {ν ε : ℝ} (p : 0< ν) (a : 0≤ ε) (s : 3*ε< ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "G" => gibbs n M ν 1 ε
local notation "H" => referenceGibbs U
local notation "K" => physicalHartree n M p zero_le_one a s
local notation "Δ" => gap149 U ν ε
variable (A : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℂ) (L T ξ : ℝ)

/- R17 (148) and (152) on the original time interval. -/
example (k : ℕ) (hk : k=2 ∨ k=4) :
    energyAppellTensor U G (collect148 (cut148 U A L T ξ) (inside148 U G H) k)=
      energyAppellTensor U G (collect148
        (fun u => ∫ t in Icc L T,portPhase ξ t*labelledSixth U A t u) (inside148 U G H) k) :=
  unaverage148 p a s A L T ξ hk

example (h : ReturnInput A) :
    piece148 U G (raw148 U A L T ξ) (fun u b =>
      if (b ∩ {3,4,5}).card=1 then
        jointCumulant G (fun i x => energyChart U x (u i)) b else 0)=
      wick152 U (∑ j : Fin 4 × Fin 3,odd152
        (term152 U G A L T ξ j.1 (pairedTail j.1 j.2)
          (pairedTail j.1 (pairedTail j.2 0)) (pairedTail j.1 (pairedTail j.2 1)))) :=
  same148_exact p a s h L T ξ

example (h : ReturnInput A) :
    let X := raw148 U A L T ξ
    energyAppellTensor U G (collect148 (cut148 U A L T ξ) (inside148 U G H) 2)=
      wick152 U (same152 U G A L T ξ)+piece148 U G X (connected148 U G 2)+
      piece148 U G X (connected148 U G 3)+piece148 U G X (fun u b =>
        if hb : b.Nonempty then double148 (pair148 U G H u) b (b.min' hb) else 0) :=
  quadratic148_exact p a s h L T ξ

example (hp : 0< ε) (hn : 0< n) (h : ReturnInput A) (l : 0≤ L) (u : L≤ T) :
    let X := raw148 U A L T ξ
    let Z := cut148 U A L T ξ
    let B := sourceRead (n:=n) (M:=M) ν 1 ε T ξ
    let F := wick152 U (odd152 (collect152 fun v w y z => q152 U K Δ ε A v w y z L T ξ))
    let E := wick152 U (odd152 (collect152 fun v w y z => error152 U K Δ ε A v w y z L T ξ))
    let D := hartreePerturbation (hartreeProfile n M p zero_le_one a s)
    let r := truePair (n:=n) (M:=M) ν 1 ε F
    B (energyAppellTensor U H Z)-B (energyAppellTensor U G Z)-
      B (energyAppellTensor U G (collect148 X (inside148 U G H) 4))-
      B (piece148 U G X (paired148 U G H))-B (piece148 U G X (connected148 U G 2))-
      B (piece148 U G X (connected148 U G 3))+(ε:ℂ)*B (D F)-B E=
      (portPhase ξ T*r T-r 0)/(slabVolume n M:ℂ) := by
  intro X Z B F E D r
  have e := r17_148_to_152 p a s hp hn h l u ξ
  dsimp only at e
  dsimp only [X,Z,B,F,E,D,r]
  rw [e]
  ring
end

section
open SlabHeat3D.EulerSum Filter PacketTopology Finset
open scoped Topology SchwartzMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 8192

/- R17 §3, using the graph in R15 (133) for each choice of labels. -/
example (b : Kept148) (t : First148 b) :
    let r := place148 ∘ orderLegs148 b t
    Connected (start148 r) (stop148 r) ∧
      ∀ v,Even (degree (start148 r) (stop148 r) univ v) :=
  ⟨connectedDouble148 _,evenDouble148 _ (place148_count _)⟩

section
variable {n M : ℕ} [NeZero M] {ν ε : ℝ} (p : 0< ν) (a : 0≤ ε) (s : 3*ε< ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "G" => gibbs n M ν 1 ε
local notation "H" => referenceGibbs U

example {A : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℂ} {d L T : ℝ}
    (k : 0≤ d) (h : PairBound A d) (l : 0≤ L) (u : L≤ T) (ξ : ℝ) :
    let X := collect148 (raw148 U A L T ξ) (paired148 U G H) 2
    let C := doubleCost148 ν d*((T-L)*ε^4)
    cLength X/Real.sqrt (slabVolume n M)≤ C ∧
      Real.sqrt (testPower ν 1 ε (energyAppellTensor U G X))≤ Real.sqrt (returnGramCost ν*2)*C :=
  r17_double148 p a s (A:=A) k h l u ξ

example (hn : 0< n) {T : ℝ} (ht : 0≤ T)
    (A : ℝ → SlabCoord (Site n M) → SlabCoord (Site n M) → ℂ)
    (η : ℝ) (h : ReturnInput (A η)) :
    correction148 U ν ε T (η/n) (returnSixSlots U (A η) T (η/n))=
      remaining148 U ν ε T A η+
      sourceRead ν 1 ε T (η/n) (energyAppellTensor U G
        (collect148 (raw148 U (Matrix.of (A η)) 0 T (η/n)) (paired148 U G H) 2)) :=
  lowerDouble148 p a s hn ht A η h
end

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)] {ν ℓ α δ B D : ℝ} (p : 0< ν)
    {ε : ℕ → ℝ} (a : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hd : 0≤ D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ D*m n)
    (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
include scale hd aspect hg

example (ha : 0< α) (d : 0< δ) (hB : δ≤ B) (L : ℕ → ℝ)
    (lo : ∀ n,0≤ L n) (hi : ∀ᶠ n in atTop,L n≤ B*n)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) :
    let q := boardDouble148 (m:=m) p a L B (fun n V η =>
      totalInput V (wrappedWindow g n) (α*ε n^2) δ B η β l)
    (∀ᶠ n in atTop,Integrable (q n)) ∧
      Tendsto (fun n => (ε n:ℂ)^2*((n:ℂ)+1)*(∫ η,q n η)) atTop (𝓝 0) := by
  have v := r17_double_total p a scale lo hi hd aspect g hg ha d hB β l
  exact ⟨v.1,by simpa only [mul_zero] using (prefactor128 a scale).mul v.2⟩

example (hl : 0<ℓ) (ha : 0< α) (d : 0< δ) (hB : δ≤ B) :
    ∃ β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ), MatchesTime ℓ B β ∧
      Tendsto (fun j => limsup (fun n =>
        if s : 3*ε n< ν^4 then
          let V := hartreeEnergyRoot n (m n) p zero_le_one (a n) s
          let A := fun η => totalInput V (wrappedWindow g n) (α*ε n^2) δ B η β
            (prescribedLists p ℓ α δ B j)
          ‖middleReading (α*ε n^2) (δ*n) (B*n) (faceCorrelationGap V ν (ε n))-
            prescribedBathGap p ℓ α δ B-(ε n:ℂ)^2*((n:ℂ)+1)*
              ((∫ t in Icc 0 (B*n),time148 p (a n) s (B*n) A t)+
                ∫ η,remaining148 V ν (ε n) (B*n) A η)‖
        else 0) atTop) atTop (𝓝 0) := by
  obtain ⟨β,h,_,t⟩ := r17_middle_no_double p a scale hd aspect g hg hl ha d hB
  exact ⟨β,h,t⟩
end

section
open SlabHeat3D.EulerSum Filter PacketTopology Finset
open scoped Topology SchwartzMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 8192

/- R17 §3. The supremum over the center precedes the displacement sum. -/
section
variable {n M : ℕ} [NeZero M] {ν ε : ℝ} (p : 0< ν) (a : 0≤ ε) (s : 3*ε< ν^4)
include p a s in
example (b : Fin 3 → Bool) :
    ∃ w : (Fin 3 → Offset n M) → ℝ,
      (∀ d l,‖blockWeight (anchored148 (gibbs n M ν 1 ε) b) d l‖≤ w d) ∧
      (∑ d,w d)≤ ε*weightCost148 ν :=
  anchored148_bound p a s b
end

/- Quantify the constants before choosing the slab, time cut, labels,
input and frequency. Use the original normalized coefficient and law. -/
example {ν B R D : ℝ} (p : 0< ν) (hb : 0≤ B) (hr : 0≤ R) (k : 0≤ D) :
    ∃ E C : ℝ,0< E ∧ 3*E< ν^4 ∧ 0< C ∧
      ∀ (n M : ℕ) [NeZero M],(n:ℝ)≤ R*M →
      ∀ (ε : ℝ) (a : 0≤ ε),ε≤ E → ∀ (s : 3*ε< ν^4)
        (A : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℂ),
        PairBound A D → ∀ L T ξ : ℝ,0≤ L → T≤ B*n → ∀ r : ℕ,r=2 ∨ r=3 →
        let U := hartreeEnergyRoot n M p zero_le_one a s
        let μ := gibbs n M ν 1 ε
        let X := collect148 (raw148 U A L T ξ) (connected148 U μ r) 2
        let b := ε*fourCost148 ν C D r*13
        cLength X/Real.sqrt (slabVolume n M)≤ b ∧
          Real.sqrt (testPower ν 1 ε (energyAppellTensor U μ X))≤ Real.sqrt (returnGramCost ν*2)*b := by
  obtain ⟨E,C,e,w,c,h⟩ := slab_position_decay p hb hr
  refine ⟨E,C,e,w,c,?_⟩
  intro n M _ ar ε a u s A g L T ξ l t r j
  exact r17_mixed148 p a s (A:=A) k g l c
    (fun x hx => h n M ar ε a u s x hx.1 (hx.2.trans t)) j ξ

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)] {ν ℓ α δ B D : ℝ} (p : 0< ν)
    {ε : ℕ → ℝ} (a : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hd : 0≤ D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ D*m n)
    (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
include scale hd aspect hg

example {r : ℕ} (hr : r=2 ∨ r=3) (ha : 0< α) (d : 0< δ) (hB : δ≤ B) (L : ℕ → ℝ)
    (lo : ∀ n,0≤ L n) (hi : ∀ᶠ n in atTop,L n≤ B*n)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) :
    let q := boardMixed148 (m:=m) p a r L B (fun n V η =>
      totalInput V (wrappedWindow g n) (α*ε n^2) δ B η β l)
    (∀ᶠ n in atTop,Integrable (q n)) ∧
      Tendsto (fun n => (ε n:ℂ)^2*((n:ℂ)+1)*(∫ η,q n η)) atTop (𝓝 0) := by
  have v := r17_mixed_total p a scale lo hi hd aspect g hg hr ha d hB β l
  exact ⟨v.1,by simpa only [mul_zero] using (prefactor128 a scale).mul v.2⟩

example (hl : 0<ℓ) (ha : 0< α) (d : 0< δ) (hB : δ≤ B) :
    ∃ β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ), MatchesTime ℓ B β ∧
      Tendsto (fun j => limsup (fun n =>
        if s : 3*ε n< ν^4 then
          let V := hartreeEnergyRoot n (m n) p zero_le_one (a n) s
          let A := fun η => totalInput V (wrappedWindow g n) (α*ε n^2) δ B η β
            (prescribedLists p ℓ α δ B j)
          ‖middleReading (α*ε n^2) (δ*n) (B*n) (faceCorrelationGap V ν (ε n))-
            prescribedBathGap p ℓ α δ B-(ε n:ℂ)^2*((n:ℂ)+1)*
              ((∫ t in Icc 0 (B*n),time148 p (a n) s (B*n) A t)+
                ∫ η,quarticSame148 V ν (ε n) (B*n) A η)‖
        else 0) atTop) atTop (𝓝 0) := by
  obtain ⟨β,h,_,t⟩ := r17_middle_quartic_same p a scale hd aspect g hg hl ha d hB
  exact ⟨β,h,t⟩
end

section
open SlabHeat3D.EulerSum Filter PacketTopology Finset
open scoped Topology SchwartzMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 8192

/- R17 §2. Split the original labelled K₄ without averaging. -/
example {n M : ℕ} [NeZero M] (V : Matrix (Site n M) (Site n M) ℝ)
    (μ : Measure (Phase n M)) (X : ComplexSlots (SlabCoord (Site n M)) 6) :
    let H := referenceGibbs V
    let K := quarticClass148 (diff148 V μ H) X
    collect148 X (inside148 V μ H) 4=K 0+K 1+K 2 :=
  quartic148_classes V μ _ X

/- Quantify the constants before choosing the slab, time cut, labels,
input and frequency. Use the original normalized coefficient and law. -/
example {ν B R D : ℝ} (p : 0< ν) (hb : 0≤ B) (hr : 0≤ R) (k : 0≤ D) :
    ∃ E C : ℝ,0< E ∧ 3*E< ν^4 ∧ 0< C ∧
      ∀ (n M : ℕ) [NeZero M],(n:ℝ)≤ R*M →
      ∀ (ε : ℝ) (a : 0≤ ε),ε≤ E → ∀ (s : 3*ε< ν^4)
        (A : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℂ),
        PairBound A D → ∀ L T ξ : ℝ,0≤ L → 0< T → T≤ B*n →
        let U := hartreeEnergyRoot n M p zero_le_one a s
        let μ := gibbs n M ν 1 ε
        let X := quarticClass148 (diff148 U μ (referenceGibbs U)) (raw148 U A L T ξ) 0
        let b := leftCost148 ν C D*ε^2*Real.sqrt T
        cLength X/Real.sqrt (slabVolume n M)≤ b ∧
          Real.sqrt (testPower ν 1 ε (energyAppellTensor U μ X))≤ Real.sqrt (slotGram148 ν 4*24)*b := by
  obtain ⟨E,C,e,w,c,h⟩ := slab_position_decay p hb hr
  refine ⟨E,C,e,w,c,?_⟩
  intro n M _ ar ε a u s A g L T ξ l ht t
  exact r17_left148 p a s (A:=A) k g l ht c.le
    (fun x hx => h n M ar ε a u s x hx.1 (hx.2.trans t)) ξ

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)] {ν ℓ α δ B D : ℝ} (p : 0< ν)
    {ε : ℕ → ℝ} (a : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hd : 0≤ D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ D*m n)
    (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
include scale hd aspect hg

example (ha : 0< α) (d : 0< δ) (hB : δ≤ B) (L : ℕ → ℝ)
    (lo : ∀ n,0≤ L n) (hi : ∀ᶠ n in atTop,L n≤ B*n)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) :
    let q := boardQuartic148 (m:=m) p a 0 L B (fun n V η =>
      totalInput V (wrappedWindow g n) (α*ε n^2) δ B η β l)
    (∀ᶠ n in atTop,Integrable (q n)) ∧
      Tendsto (fun n => (ε n:ℂ)^2*((n:ℂ)+1)*(∫ η,q n η)) atTop (𝓝 0) := by
  have w := weightedLeft148 p a scale lo hi hd aspect (d.trans_le hB)
  have v := quarticTotal148 p a scale hd aspect g hg w ha d hB β l
  exact ⟨v.1,by simpa only [mul_zero] using (prefactor128 a scale).mul v.2⟩

example (hl : 0<ℓ) (ha : 0< α) (d : 0< δ) (hB : δ≤ B) :
    ∃ β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ), MatchesTime ℓ B β ∧
      Tendsto (fun j => limsup (fun n =>
        if s : 3*ε n< ν^4 then
          let V := hartreeEnergyRoot n (m n) p zero_le_one (a n) s
          let A := fun η => totalInput V (wrappedWindow g n) (α*ε n^2) δ B η β
            (prescribedLists p ℓ α δ B j)
          ‖middleReading (α*ε n^2) (δ*n) (B*n) (faceCorrelationGap V ν (ε n))-
            prescribedBathGap p ℓ α δ B-(ε n:ℂ)^2*((n:ℂ)+1)*
              ((∫ t in Icc 0 (B*n),time148 p (a n) s (B*n) A t)+
                ∫ η,crossSame148 V ν (ε n) (B*n) A η)‖
        else 0) atTop) atTop (𝓝 0) := by
  obtain ⟨β,h,_,t⟩ := r17_middle_cross_same p a scale hd aspect g hg hl ha d hB
  exact ⟨β,h,t⟩
end

section
open SlabHeat3D.EulerSum Filter PacketTopology Finset
open scoped Topology SchwartzMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 8192

/- R17 §2. The physical position row and column are absolutely
summable with the two powers of ε, including ε = 0. -/
section
variable {n M : ℕ} [NeZero M] {ν ε : ℝ} (p : 0< ν) (a : 0≤ ε) (s : 3*ε< ν^4)
include p a s in
example (l : Site n M) :
    let U := hartreeEnergyRoot n M p zero_le_one a s
    let Δ := delta44 U ν ε
    (∑ b,‖Δ (.inl l) b‖)≤ crossGap148 ν*ε^2 ∧
      (∑ b,‖Δ b (.inl l)‖)≤ crossGap148 ν*ε^2 :=
  ⟨cross148_row p a s l,cross148_column p a s l⟩
end

/- Quantify the constants before choosing the slab, time cut, labels,
input and frequency. Use the original normalized coefficient and law. -/
example {ν B R D : ℝ} (p : 0< ν) (hb : 0≤ B) (hr : 0≤ R) (k : 0≤ D) :
    ∃ E C : ℝ,0< E ∧ 3*E< ν^4 ∧ 0< C ∧
      ∀ (n M : ℕ) [NeZero M],(n:ℝ)≤ R*M →
      ∀ (ε : ℝ) (a : 0≤ ε),ε≤ E → ∀ (s : 3*ε< ν^4)
        (A : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℂ),
        PairBound A D → ∀ L T ξ : ℝ,0≤ L → T≤ B*n →
        let U := hartreeEnergyRoot n M p zero_le_one a s
        let μ := gibbs n M ν 1 ε
        let X := quarticClass148 (diff148 U μ (referenceGibbs U)) (raw148 U A L T ξ) 1
        let b := crossCost148 ν C D*ε^2
        cLength X/Real.sqrt (slabVolume n M)≤ b ∧
          Real.sqrt (testPower ν 1 ε (energyAppellTensor U μ X))≤ Real.sqrt (slotGram148 ν 4*24)*b := by
  obtain ⟨E,C,e,w,c,h⟩ := slab_position_decay p hb hr
  refine ⟨E,C,e,w,c,?_⟩
  intro n M _ ar ε a u s A g L T ξ l t
  exact r17_cross148 p a s (A:=A) k g l c
    (fun x hx => h n M ar ε a u s x hx.1 (hx.2.trans t)) ξ

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)] {ν ℓ α δ B D : ℝ} (p : 0< ν)
    {ε : ℕ → ℝ} (a : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hd : 0≤ D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ D*m n)
    (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
include scale hd aspect hg

example (ha : 0< α) (d : 0< δ) (hB : δ≤ B) (L : ℕ → ℝ)
    (lo : ∀ n,0≤ L n) (hi : ∀ᶠ n in atTop,L n≤ B*n)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) :
    let q := boardQuartic148 (m:=m) p a 1 L B (fun n V η =>
      totalInput V (wrappedWindow g n) (α*ε n^2) δ B η β l)
    (∀ᶠ n in atTop,Integrable (q n)) ∧
      Tendsto (fun n => (ε n:ℂ)^2*((n:ℂ)+1)*(∫ η,q n η)) atTop (𝓝 0) := by
  have w := weightedCross148 p a scale lo hi hd aspect (d.trans_le hB)
  have v := quarticTotal148 p a scale hd aspect g hg w ha d hB β l
  exact ⟨v.1,by simpa only [mul_zero] using (prefactor128 a scale).mul v.2⟩

example (hl : 0<ℓ) (ha : 0< α) (d : 0< δ) (hB : δ≤ B) :
    ∃ β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ), MatchesTime ℓ B β ∧
      Tendsto (fun j => limsup (fun n =>
        if s : 3*ε n< ν^4 then
          let V := hartreeEnergyRoot n (m n) p zero_le_one (a n) s
          let A := fun η => totalInput V (wrappedWindow g n) (α*ε n^2) δ B η β
            (prescribedLists p ℓ α δ B j)
          ‖middleReading (α*ε n^2) (δ*n) (B*n) (faceCorrelationGap V ν (ε n))-
            prescribedBathGap p ℓ α δ B-(ε n:ℂ)^2*((n:ℂ)+1)*
              ((∫ t in Icc 0 (B*n),time148 p (a n) s (B*n) A t)+
                ∫ η,innerSame148 V ν (ε n) (B*n) A η)‖
        else 0) atTop) atTop (𝓝 0) := by
  obtain ⟨β,h,_,t⟩ := r17_middle_inner_same p a scale hd aspect g hg hl ha d hB
  exact ⟨β,h,t⟩
end


section
open SlabHeat3D.EulerSum Filter PacketTopology Finset
open scoped Topology SchwartzMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 8192

/- R17 §2, contract two i legs, retain the original row and its reflection sign. -/
section
variable {n M : ℕ} [NeZero M] {ν ε : ℝ} (p : 0< ν) (a : 0≤ ε) (s : 3*ε< ν^4)
local notation "J" => SlabCoord (Site n M)
local notation "V" => hartreeEnergyRoot n M p zero_le_one a s
local notation "G" => gibbs n M ν 1 ε

example (A : Matrix J J ℂ) {d L T : ℝ} (k : 0≤ d) (h : PairBound A d) (o : ReturnInput A)
    (l : 0≤ L) (u : L≤ T) (ξ : ℝ) :
    let D := diff148 V G (referenceGibbs V)
    let Y := innerMatrix148 V D A L T ξ
    quarticClass148 D (raw148 V A L T ξ) 2=triple148 V Y ∧
      ReturnFrame Y ((T-L)*(innerCost148 ν d*ε^2)) ∧
      ∀ i b,Y (mirrorSite i) (packetMirror b)= -Y i b :=
  ⟨innerClass148 _ _ _ _ _ _,innerMatrix148_frame p a s k h l u ξ,
    innerMatrix148_mirror p a s o L T ξ⟩

example (hn : 0< n) {B K : ℝ} (hb : 0≤ B) (k : 0≤ K)
    (Y : Site n M → J → ℂ) (h : ReturnFrame Y K) (ξ : ℝ) :
    ‖sourceRead ν 1 ε (B*n) ξ (energyAppellTensor V G (triple148 V Y))-
      sourceRead ν 1 ε (B*n) ξ (energyAppellTensor V (referenceGibbs V) (triple148 V Y))‖≤
      innerError148 ν B K*ε^2 :=
  innerRead148_error p a s hn hb k h ξ
end

example {ν B R d D : ℝ} (p : 0< ν) (hb : 0< B) (hd : 0≤ R) (k : 0≤ d) (m : 0≤ D) :
    ∃ E C : ℝ,0< E ∧ 0≤ C ∧ ∀ (n M : ℕ) [NeZero M] (ε : ℝ) (a : 0≤ ε),ε≤ E →
      ∀ (s : 3*ε< ν^4),0< n → (n:ℝ)≤ R*M → (n:ℝ)*ε^2≤ D →
      ∀ A : SlabCoord (Site n M) → SlabCoord (Site n M) → ℂ, ReturnInput A → PairBound A d →
      ∀ L ξ,0≤ L → L≤ B*n →
        let V := hartreeEnergyRoot n M p zero_le_one a s
        let z := quarticRead148 2 V ν ε L (B*n) ξ A
        ‖z‖≤ C ∧ ∀ r,1≤ r → r≤ B*n → ‖z‖≤ C*rate42 n ε ξ r :=
  r17_inner148 p hb hd k m

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)] {ν ℓ α δ B D : ℝ} (p : 0< ν)
    {ε : ℕ → ℝ} (a : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hd : 0≤ D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ D*m n)
    (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
include scale hd aspect hg

example (ha : 0< α) (d : 0< δ) (hB : δ≤ B) (L : ℕ → ℝ)
    (lo : ∀ n,0≤ L n) (hi : ∀ᶠ n in atTop,L n≤ B*n)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) :
    let q := boardQuartic148 (m:=m) p a 2 L B (fun n V η =>
      totalInput V (wrappedWindow g n) (α*ε n^2) δ B η β l)
    (∀ᶠ n in atTop,Integrable (q n)) ∧
      Tendsto (fun n => (ε n:ℂ)^2*((n:ℂ)+1)*(∫ η,q n η)) atTop (𝓝 0) := by
  have v := r17_inner_total (m:=m) p a scale lo hi hd aspect g hg ha d hB β l
  exact ⟨v.1,by simpa only [mul_zero] using (prefactor128 a scale).mul v.2⟩

example (hl : 0<ℓ) (ha : 0< α) (d : 0< δ) (hB : δ≤ B) :
    ∃ β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ), MatchesTime ℓ B β ∧
      Tendsto (fun j => limsup (fun n =>
        if s : 3*ε n< ν^4 then
          let V := hartreeEnergyRoot n (m n) p zero_le_one (a n) s
          let A := fun η => totalInput V (wrappedWindow g n) (α*ε n^2) δ B η β
            (prescribedLists p ℓ α δ B j)
          ‖middleReading (α*ε n^2) (δ*n) (B*n) (faceCorrelationGap V ν (ε n))-
            prescribedBathGap p ℓ α δ B-(ε n:ℂ)^2*((n:ℂ)+1)*
              ((∫ t in Icc 0 (B*n),time148 p (a n) s (B*n) A t)+
                ∫ η,sourceRead ν 1 (ε n) (B*n) (η/n) (wick152 V (same152 V
                  (gibbs n (m n) ν 1 (ε n)) (Matrix.of (A η)) 0 (B*n) (η/n))))‖
        else 0) atTop) atTop (𝓝 0) := by
  obtain ⟨β,h,_,t⟩ := r17_middle_same_only p a scale hd aspect g hg hl ha d hB
  exact ⟨β,h,t⟩
end


section
open SlabHeat3D.EulerSum Filter PacketTopology Finset
open scoped Topology SchwartzMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 8192

/- R17 (152) to (154), with the original momentum reversal and both
normalizations. Only the late endpoint vanishes on each finite board. -/
section
variable {n M : ℕ} [NeZero M] {ν ε : ℝ} (p : 0< ν) (a : 0≤ ε) (s : 3*ε< ν^4)
local notation "J" => SlabCoord (Site n M)
local notation "V" => hartreeEnergyRoot n M p zero_le_one a s

example (hn : 0< n) {ℓ z δ B : ℝ} (hl : 0<ℓ) (hz : 0≤ z)
    (d : 0< δ) (hb : δ≤ B) (w : Fin (n+1) → ℂ)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (inv : MatchesTime ℓ B β)
    (l : List (FixedProduct (ℓ*B))) :
    let f := fun η => portPhase (η/n) (B*n)*
      truePair ν 1 ε (testQ152 p a s (Matrix.of (totalInput V w z δ B η β l)) (B*n) (η/n)) (B*n)/
        (slabVolume n M:ℂ)
    Integrable f ∧ (∫ η,f η)=0 :=
  r17_end152 p a s hn hl hz d hb w β inv l

example (X : Matrix J J ℂ) {d : ℝ} (h : PairBound (hessian152 V X) d) :
    truePair ν 1 ε (wick152 V X) 0=
      (1/2:ℂ)*∑ o : BathPort M,faceSign o*hessian152 V X (portLeg n o) (portLeg n o) ∧
    ‖truePair ν 1 ε (wick152 V X) 0/(slabVolume n M:ℂ)‖≤ d/((n:ℝ)+1) :=
  ⟨initial152_trace p a s X,initial152_rank p a s h⟩

example (hp : 0< ε) (hn : 0< n) {T : ℝ} (ht : 0≤ T) (A : ℝ → J → J → ℂ) (η : ℝ) :
    let Q := testQ152 p a s (Matrix.of (A η)) T (η/n)
    let E := testE152 p a s (Matrix.of (A η)) T (η/n)
    let H := hartreePerturbation (hartreeProfile n M p zero_le_one a s)
    let R := sourceRead (n:=n) (M:=M) ν 1 ε T (η/n)
    sameOnly148 V ν ε T A η=
      portPhase (η/n) T*truePair ν 1 ε Q T/(slabVolume n M:ℂ)-
        truePair ν 1 ε Q 0/(slabVolume n M:ℂ)+(R E-(ε:ℂ)*R (H Q)) :=
  endpoint152_balance p a s hp hn ht A η
end

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)] {ν ℓ α δ B D : ℝ} (p : 0< ν)
    {ε : ℕ → ℝ} (a : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hd : 0≤ D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ D*m n)
    (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
include scale hd aspect hg

example (hl : 0<ℓ) (ha : 0< α) (d : 0< δ) (hB : δ≤ B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (inv : MatchesTime ℓ B β)
    (l : List (FixedProduct (ℓ*B))) :
    let q := boardInitial152 (m:=m) p a g α δ B β l
    (∀ᶠ n in atTop,Integrable (q n)) ∧
      Tendsto (fun n => (ε n:ℂ)^2*((n:ℂ)+1)*(∫ η,q n η)) atTop (𝓝 0) := by
  have v := r17_initial152 (m:=m) p a scale hd aspect g hg hl ha d hB β inv l
  exact ⟨v.1,by simpa only [mul_zero] using (prefactor128 a scale).mul v.2⟩

example (hl : 0<ℓ) (ha : 0< α) (d : 0< δ) (hB : δ≤ B) :
    ∃ β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ), MatchesTime ℓ B β ∧
      Tendsto (fun j => limsup (fun n =>
        if s : 3*ε n< ν^4 then
          let V := hartreeEnergyRoot n (m n) p zero_le_one (a n) s
          let A := fun η => totalInput V (wrappedWindow g n) (α*ε n^2) δ B η β
            (prescribedLists p ℓ α δ B j)
          ‖middleReading (α*ε n^2) (δ*n) (B*n) (faceCorrelationGap V ν (ε n))-
            prescribedBathGap p ℓ α δ B-(ε n:ℂ)^2*((n:ℂ)+1)*
              ((∫ t in Icc 0 (B*n),time148 p (a n) s (B*n) A t)+
                ∫ η,interior152 p (a n) s (B*n) A η)‖
        else 0) atTop) atTop (𝓝 0) := by
  obtain ⟨β,h,_,t⟩ := r17_middle_interior p a scale hd aspect g hg hl ha d hB
  exact ⟨β,h,t⟩
end


section
open SlabHeat3D.EulerSum Filter PacketTopology Finset
open scoped Topology SchwartzMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 8192

/- R17 (152) and (154), including both ordered errors, the actual source,
and the sign of the surviving quadratic after the list limit. -/
section
variable {n M : ℕ} [NeZero M] {ν ε : ℝ} (p : 0< ν) (a : 0≤ ε) (s : 3*ε< ν^4)
local notation "J" => SlabCoord (Site n M)
local notation "V" => hartreeEnergyRoot n M p zero_le_one a s

example (hp : 0< ε) (hn : 0< n) {B d : ℝ} (hb : 0≤ B)
    (A : Matrix J J ℂ) (k : 0≤ d) (h : PairBound A d) (ξ : ℝ) :
    let b := 6*budget152 ν d ε 0 (B*n)
    ‖sourceRead ν 1 ε (B*n) ξ (testE152 p a s A (B*n) ξ)‖≤
      Real.sqrt B*polarSize ν (((1+1/ν)*(b+b))*(1+1/ν)) :=
  errorRead152_bound p a s hp hn hb k h ξ

example (hp : 0< ε) {B d D : ℝ} (hb : 0≤ B)
    (A : Matrix J J ℂ) (k : 0≤ d) (h : PairBound A d) (m : (n:ℝ)*ε^2≤ D) (ξ : ℝ) :
    let X := forceHessian152 p a s A (B*n) ξ
    let Y := forceRows152 ε X
    (ε:ℂ) • fourthInput V X=energyAppellTensor V (referenceGibbs V) (triple148 V Y) ∧
      ReturnFrame Y (forceCost152 ν B d D) ∧
      ∀ l j,Y (mirrorSite l) (packetMirror j)= -Y l j :=
  ⟨forceTensor152 p a s _,forceRows152_board p a s hp hb k h m ξ⟩

example (hn : 0< n) {T : ℝ} (ht : 0≤ T) (A : ℝ → J → J → ℂ) (η : ℝ) :
    let R := sourceRead (n:=n) (M:=M) ν 1 ε T (η/n)
    let Q := testQ152 p a s (Matrix.of (A η)) T (η/n)
    let L := fourthWick V (returnInputMatrix V (forceDiagonal V Q))
    interior152 p a s T A η= -(ε:ℂ)*R L+
      (R (testE152 p a s (Matrix.of (A η)) T (η/n))-
       (ε:ℂ)*R (fourthInput V (forceHessian152 p a s (Matrix.of (A η)) T (η/n)))) :=
  interior152_split p a s hn ht A η
end

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)] {ν ℓ α δ B D : ℝ} (p : 0< ν)
    {ε : ℕ → ℝ} (a : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hd : 0≤ D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ D*m n)
    (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
include scale hd aspect hg

example (hl : 0<ℓ) (ha : 0< α) (d : 0< δ) (hB : δ≤ B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) :
    let q := boardRead152 (m:=m) p a (errorFamily152 p a B) (fun n V η =>
      totalInput V (wrappedWindow g n) (α*ε n^2) δ B η β l)
    (∀ᶠ n in atTop,Integrable (q n)) ∧
      Tendsto (fun n => (ε n:ℂ)^2*((n:ℂ)+1)*(∫ η,q n η)) atTop (𝓝 0) := by
  have v := weightedTotal152 (m:=m) p a scale
    (weightedError152 p a scale hl (d.trans_le hB)) hd aspect g hg ha d hB β l
  exact ⟨v.1,by simpa only [mul_zero] using (prefactor128 a scale).mul v.2⟩

example (hl : 0<ℓ) (ha : 0< α) (d : 0< δ) (hB : δ≤ B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) :
    let q := boardRead152 (m:=m) p a (highFamily152 p a B) (fun n V η =>
      totalInput V (wrappedWindow g n) (α*ε n^2) δ B η β l)
    (∀ᶠ n in atTop,Integrable (q n)) ∧
      Tendsto (fun n => (ε n:ℂ)^2*((n:ℂ)+1)*(∫ η,q n η)) atTop (𝓝 0) := by
  have v := weightedTotal152 (m:=m) p a scale
    (weightedHigh152 p a scale hl hd aspect (d.trans_le hB)) hd aspect g hg ha d hB β l
  exact ⟨v.1,by simpa only [mul_zero] using (prefactor128 a scale).mul v.2⟩

example (hl : 0<ℓ) (ha : 0< α) (d : 0< δ) (hB : δ≤ B) :
    ∃ β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ), MatchesTime ℓ B β ∧
      Tendsto (fun j => limsup (fun n =>
        if s : 3*ε n< ν^4 then
          let V := hartreeEnergyRoot n (m n) p zero_le_one (a n) s
          let A := fun η => totalInput V (wrappedWindow g n) (α*ε n^2) δ B η β
            (prescribedLists p ℓ α δ B j)
          ‖middleReading (α*ε n^2) (δ*n) (B*n) (faceCorrelationGap V ν (ε n))-
            prescribedBathGap p ℓ α δ B-(ε n:ℂ)^2*((n:ℂ)+1)*
              ((∫ t in Icc 0 (B*n),time148 p (a n) s (B*n) A t)+
                ∫ η,-(ε n:ℂ)*sourceRead ν 1 (ε n) (B*n) (η/n)
                  (forceLow152 p (a n) s (Matrix.of (A η)) (B*n) (η/n)))‖
        else 0) atTop) atTop (𝓝 0) := by
  obtain ⟨β,h,_,t⟩ := r17_middle_low152 p a scale hd aspect g hg hl ha d hB
  exact ⟨β,h,t⟩
end


section
open SlabHeat3D.EulerSum Filter PacketTopology Finset
open scoped Topology SchwartzMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 8192

/- R17 (154) with the original sign, site volume and order of limits. -/
section
variable {n M : ℕ} [NeZero M] {ν ε : ℝ} (p : 0< ν) (a : 0≤ ε) (s : 3*ε< ν^4)
local notation "J" => SlabCoord (Site n M)
local notation "V" => hartreeEnergyRoot n M p zero_le_one a s


example (X : Matrix J J ℂ) (i : Site n M) :
    (complexChart V⁻¹*hessian152 V (generator152 V X)*(complexChart V⁻¹)ᵀ)
      (.inl i) (.inl i)=(-2:ℂ)*forceDiagonal V (wick152 V X) i :=
  diagonal152_adjoint p a s X i

example (X : Matrix J J ℂ) :
    (Real.sqrt (slabVolume n M))⁻¹*cLength (forceDiagonal V (wick152 V X))≤
      (1+1/ν)^4*size44 (generator152 V X) :=
  diagonal152_size p a s X

include p a s in
example (d : Site n M → ℂ) :
    testPower ν 1 ε (returnFluctuation ν ε d)≤
      ((Real.sqrt (slabVolume n M))⁻¹*cLength d)^2*returnStaticCost ν :=
  diagonal152_power p a s d

example (hn : 0< n) {B : ℝ} (hb : 0≤ B) (ξ : ℝ) (A : J → J → ℂ) :
    ‖-(ε:ℂ)*sourceRead ν 1 ε (B*n) ξ
      (forceLow152 p a s (Matrix.of A) (B*n) ξ)‖≤
        Real.sqrt B*(3*Real.sqrt (returnStaticCost ν))*(1+1/ν)^4*
          (ε*size44 (generator152 V (odd152 (rawQ152 p a s (Matrix.of A) (B*n) ξ)))) :=
  lowValue152_small p a s hn hb ξ A
end

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)] {ν ℓ α δ B D : ℝ} (p : 0< ν)
    {ε : ℕ → ℝ} (a : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hd : 0≤ D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ D*m n)
    (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
include scale hd aspect hg

example (hl : 0<ℓ) (ha : 0< α) (d : 0< δ) (hB : δ≤ B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) (η : ℝ) :
    Tendsto (fun n =>
    if s : 3*ε n< ν^4 then
      let V := hartreeEnergyRoot n (m n) p zero_le_one (a n) s
      let A := totalInput V (wrappedWindow g n) (α*ε n^2) δ B η β l
      (-(ε n:ℂ))*sourceRead ν 1 (ε n) (B*n) (η/n)
        (forceLow152 p (a n) s (Matrix.of A) (B*n) (η/n))
    else 0) atTop (𝓝 0) :=
  low152_fixed p a scale hd aspect g hg hl ha d hB β l η

example (hl : 0<ℓ) (ha : 0< α) (d : 0< δ) (hB : δ≤ B) :
    ∃ β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ), MatchesTime ℓ B β ∧
      (∀ j,Tendsto (fun n => ∫ η : ℝ,
        if s : 3*ε n< ν^4 then
          let V := hartreeEnergyRoot n (m n) p zero_le_one (a n) s
          let A := totalInput V (wrappedWindow g n) (α*ε n^2) δ B η β
            (prescribedLists p ℓ α δ B j)
          correction148 V ν (ε n) (B*n) (η/n) (returnSixSlots V A (B*n) (η/n))
        else 0) atTop (𝓝 0)) ∧
      Tendsto (fun j => limsup (fun n =>
        if s : 3*ε n< ν^4 then
          let V := hartreeEnergyRoot n (m n) p zero_le_one (a n) s
          let A := fun η => totalInput V (wrappedWindow g n) (α*ε n^2) δ B η β
            (prescribedLists p ℓ α δ B j)
          ‖middleReading (α*ε n^2) (δ*n) (B*n) (faceCorrelationGap V ν (ε n))-
            prescribedBathGap p ℓ α δ B-(ε n:ℂ)^2*((n:ℂ)+1)*
              (∫ t in Icc 0 (B*n),time148 p (a n) s (B*n) A t)‖
        else 0) atTop) atTop (𝓝 0) := by
  obtain ⟨β,inv,h,_,t⟩ := r17_middle_154 p a scale hd aspect g hg hl ha d hB
  exact ⟨β,inv,fun j => (h j).2,t⟩
end

section
open SlabHeat3D.EulerSum Filter PacketTopology Finset
open scoped Topology SchwartzMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 8192

/- R21 (188) and (190) on the exact input of (119), and the first
pairing of R22 (200). Keep the signs, volume factors and order of limits. -/
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)] {ν ℓ α δ B D : ℝ} (p : 0< ν)
    {ε : ℕ → ℝ} (a : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hd : 0≤ D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ D*m n)
    (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
local notation "V" => fun n (s : 3*ε n< ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
local notation "A₀" => fun n s (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) l η =>
  faceAngularDensity n (α*ε n^2) δ B η • faceHessian (V n s) (η/n)+
    ((n:ℂ)/(n+1)) • bulkSumInput (V n s) (wrappedWindow g n) B η β l
local notation "J₀" => fun β l (n : ℕ) =>
  dite (3*ε n< ν^4) (fun s => time148 p (a n) s (B*n) (A₀ n s β l)) (fun _ => 0)
local notation "G₀" => fun β l (n : ℕ) (x : ℝ) =>
  (n:ℂ)*Set.indicator (Ici ((n:ℝ)^((9:ℝ)/10))) (J₀ β l n) ((n:ℝ)*x)

include scale hd aspect hg

example (hl : 0<ℓ) (ha : 0< α) (d : 0< δ) (hB : δ≤ B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (inv : MatchesTime ℓ B β)
    (l : List (FixedProduct (ℓ*B))) :
    ∃ C : ℝ,0≤ C ∧ ∃ e : ℕ → ℝ,Tendsto e atTop (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop,
      (∫ t in Icc 0 ((n:ℝ)^((9:ℝ)/10)),‖J₀ β l n t‖)≤ e n ∧
      (∫ t in Icc ((n:ℝ)^((9:ℝ)/10)) (B*n),‖J₀ β l n t‖^2)≤ C^2/n := by
  obtain ⟨C,k,e,z,r⟩ := total190 p a scale hd aspect g hg hl ha d hB β inv l
  refine ⟨C,k,e,z,?_⟩
  filter_upwards [r,fourth_boards p a scale] with n h t
  simp only [dif_pos t.1]
  exact ⟨(h.2 t.1).time.short,(h.2 t.1).time.long⟩

example (hl : 0<ℓ) (ha : 0< α) (d : 0< δ) (hB : δ≤ B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (inv : MatchesTime ℓ B β)
    (l : List (FixedProduct (ℓ*B))) :
    ∃ C : ℝ,0≤ C ∧ ∃ e : ℕ → ℝ,Tendsto e atTop (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop,
      MemLp (G₀ β l n) 2 (volume.restrict (Icc 0 B)) ∧
      (∫ x in Icc 0 B,‖G₀ β l n x‖^2)≤ C^2 ∧
      IntegrableOn (fun x : ℝ => (n:ℂ)*J₀ β l n ((n:ℝ)*x)-G₀ β l n x) (Icc 0 B) ∧
      (∫ x in Icc 0 B,‖(n:ℂ)*J₀ β l n ((n:ℝ)*x)-G₀ β l n x‖)≤ e n ∧
      ‖(∫ t in Icc 0 (B*n),J₀ β l n t)-(∫ x in Icc 0 B,G₀ β l n x)‖≤ e n :=
  r21_188 p a scale hd aspect g hg hl ha d hB β inv l

example (hl : 0<ℓ) (ha : 0< α) (d : 0< δ) (hB : δ≤ B) :
    ∃ β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ), MatchesTime ℓ B β ∧
      (∀ j,IsBoundedUnder (· ≤ ·) atTop
        (middle190Error (m:=m) p a g α δ B β (prescribedLists p ℓ α δ B j))) ∧
      Tendsto (fun j => limsup (fun n =>
        if s : 3*ε n< ν^4 then
          ‖middleReading (α*ε n^2) (δ*n) (B*n) (faceCorrelationGap (V n s) ν (ε n))-
            prescribedBathGap p ℓ α δ B-(ε n:ℂ)^2*((n:ℂ)+1)*
              (∫ x in Icc 0 B,G₀ β (prescribedLists p ℓ α δ B j) n x)‖
        else 0) atTop) atTop (𝓝 0) := by
  obtain ⟨β,inv,_,h,t⟩ := r21_middle_190 p a scale hd aspect g hg hl ha d hB
  exact ⟨β,inv,fun j => isBoundedUnder_of_eventually_le
    ((h j 1 one_pos).mono fun _ u => u.le),t⟩

example (hl : 0<ℓ) (ha : 0< α) (d : 0< δ) (hB : δ≤ B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (inv : MatchesTime ℓ B β)
    (l : List (FixedProduct (ℓ*B))) :
    let f := fun n (η : ℝ) => if s : 3*ε n< ν^4 then
      sourceRead ν 1 (ε n) (B*n) (η/n)
        (energyAppellTensor (V n s) (gibbs n (m n) ν 1 (ε n))
          (nextLayerX (V n s) (growingWindows B n)
            (paperWeights (growingWindows B n) (fun _ => 1) (η/n))
            (halfSlots (A₀ n s β l η)) 1))
      else 0
    (∀ᶠ n : ℕ in atTop,Integrable (f n) ∧ (∫ η,f n η)=∫ t in Icc 0 (B*n),J₀ β l n t) ∧
    Tendsto (fun n => (∫ η,f n η)-(∫ x in Icc 0 B,G₀ β l n x)) atTop (𝓝 0) :=
  ⟨source190_exact (m:=m) p a scale g hl ha d hB β inv l,
    source190_mass p a scale hd aspect g hg hl ha d hB β inv l⟩
end

section
open SlabHeat3D.EulerSum Filter PacketTopology Finset
open scoped Topology SchwartzMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 8192

/- R22 §6 before the fixed-layer substitutions, and §1 on labelled tensors. -/
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)] {ν ℓ α δ B D : ℝ} (p : 0< ν)
    {ε : ℕ → ℝ} (a : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hd : 0≤ D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ D*m n)
    (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
local notation "V" => fun n (s : 3*ε n< ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
local notation "A₀" => fun n s (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) l η =>
  faceAngularDensity n (α*ε n^2) δ B η • faceHessian (V n s) (η/n)+
    ((n:ℂ)/(n+1)) • bulkSumInput (V n s) (wrappedWindow g n) B η β l
local notation "J₀" => fun β l (n : ℕ) =>
  dite (3*ε n< ν^4) (fun s => time148 p (a n) s (B*n) (A₀ n s β l)) (fun _ => 0)
local notation "G₀" => fun β l (n : ℕ) (x : ℝ) =>
  (n:ℂ)*Set.indicator (Ici ((n:ℝ)^((9:ℝ)/10))) (J₀ β l n) ((n:ℝ)*x)


local notation "X₀" => fun β l n s η => halfSlots (A₀ n s β l η)
local notation "T₀" => fun β l (n : ℕ) (η : ℝ) =>
  dite (3*ε n< ν^4) (fun s =>
    appellStart p zero_le_one (a n) (η/n) s (growingWindows B n) (fun _ => 1)
      (X₀ β l n s η) (B*n)
  ) (fun _ => 0)
local notation "P₀" => fun β l (L n : ℕ) (η : ℝ) =>
  dite (3*ε n< ν^4) (fun s =>
    appellStart p zero_le_one (a n) (η/n) s (growingWindows B n) (fun _ => 1) (X₀ β l n s η) (B*n)-
      incomingRead p zero_le_one (a n) (η/n) s (growingWindows B n) (fun _ => 1) (X₀ β l n s η) (B*n) 1+
      ∑ i ∈ range (L-1),(ε n:ℂ)^i*(
        averageRead p zero_le_one (a n) (η/n) s (growingWindows B n) (fun _ => 1) (X₀ β l n s η) (B*n) (i+1)+
        remainderRead p zero_le_one (a n) (η/n) s (growingWindows B n) (fun _ => 1) (X₀ β l n s η) (B*n) (i+1))
  ) (fun _ => 0)

example {n M : ℕ} [NeZero M] (U : Matrix (Site n M) (Site n M) ℝ)
    (b ξ : ℝ) (x : ComplexSlots (SlabCoord (Site n M)) 2) (j : ℕ) :
    let r := growingWindows b n
    let w := paperWeights r (fun _ => 1) ξ
    symSlots (∑ t,v191 U b ξ x (j+1) t)=
      ((Real.sqrt n : ℂ)⁻¹)^(j+1) • layerY U r w x (j+1) ∧
    symSlots (∑ t,u191 U b ξ x j t)=
      ((Real.sqrt n : ℂ)⁻¹)^j • nextLayerX U r w x j :=
  ⟨propagated191 U b ξ x j,(normalized191 U b ξ x j).2⟩

include scale hd aspect hg

example (ha : 0< α) (d : 0< δ) (hB : δ≤ B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) (j : ℕ) :
    ∃ b : ℝ → ℝ,Integrable b ∧ ∀ᶠ n in atTop,∀ s : 3*ε n< ν^4,
      ∀ η : ℝ,∀ t : Path191 (j+1),
        layerSize (u191 (V n s) B (η/n) (X₀ β l n s η) j t)+
          layerSize (v191 (V n s) B (η/n) (X₀ β l n s η) (j+1) t)≤ b η :=
  r22_191_size p a scale hd aspect g hg ha d hB β l j

example (hl : 0<ℓ) (ha : 0< α) (d : 0< δ) (hB : δ≤ B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (inv : MatchesTime ℓ B β)
    (l : List (FixedProduct (ℓ*B))) :
    (∀ᶠ L in atTop,∀ᶠ n in atTop,Integrable (T₀ β l n) ∧ Integrable (P₀ β l L n)) ∧
    (∀ᶠ L in atTop,IsBoundedUnder (· ≤ ·) atTop
      (fun n => ‖∫ η,T₀ β l n η-P₀ β l L n η‖)) ∧
    Tendsto (fun L => limsup (fun n => ‖∫ η,T₀ β l n η-P₀ β l L n η‖) atTop)
      atTop (𝓝 0) :=
  r22_truncate_200 p a scale hd aspect g hg hl ha d hB β inv l

example (hl : 0<ℓ) (ha : 0< α) (d : 0< δ) (hB : δ≤ B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (inv : MatchesTime ℓ B β)
    (l : List (FixedProduct (ℓ*B))) :
    (∀ᶠ L in atTop,IsBoundedUnder (· ≤ ·) atTop
      (fun n => ‖(∫ x in Icc 0 B,G₀ β l n x)-(∫ η,P₀ β l L n η)‖)) ∧
    Tendsto (fun L => limsup (fun n =>
      ‖(∫ x in Icc 0 B,G₀ β l n x)-(∫ η,P₀ β l L n η)‖) atTop) atTop (𝓝 0) :=
  mass200_truncate p a scale hd aspect g hg hl ha d hB β inv l
end

section
open SlabHeat3D.EulerSum Filter PacketTopology Finset
open scoped Topology SchwartzMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 8192

/- R22 (193) and the two-old and late-time parts of (192). -/
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)] {ν ℓ α δ B D : ℝ} (p : 0< ν)
    {ε : ℕ → ℝ} (a : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hd : 0≤ D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ D*m n)
    (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
local notation "V" => fun n (s : 3*ε n< ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
local notation "A₀" => fun n s (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) l η =>
  faceAngularDensity n (α*ε n^2) δ B η • faceHessian (V n s) (η/n)+
    ((n:ℂ)/(n+1)) • bulkSumInput (V n s) (wrappedWindow g n) B η β l

local notation "X₀" => fun β l n s η => halfSlots (A₀ n s β l η)

example {n M k d : ℕ} [NeZero M] (u : RelativeStep) (U : Matrix (Site n M) (Site n M) ℝ)
    (e : MarkLayout k d) (c : Fin 2 → Bool) (x : ComplexSlots (SlabCoord (Site n M)) k)
    (v : Fin d → SlabCoord (Site n M)) (i j : Site n M)
    (hn : (j.1.val:ℤ)-i.1.val=u.1) (hy : j.2.1-i.2.1=(u.2.1:ZMod M))
    (hz : j.2.2-i.2.2=(u.2.2:ZMod M)) :
    offset193 u U 0 e c x (v,i)=∑ b,
      ((siteReadingRow U⁻¹ (c 0) i (b 0)*siteReadingRow U⁻¹ (c 1) j (b 1):ℝ):ℂ)*
        x (putMarks e b v) := by
  rw [offset193_at u U 0 e c x v i j hn hy hz]
  simp only [reading_row_zero]

example :
    Tendsto (fun h : ℝ => (1+h)^(-((1:ℝ)/13))) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => Real.sqrt ((∫ t in Icc (0:ℝ) n,
      ((1+t)^(-((1:ℝ)/13)))^2)/(n:ℝ))) atTop (𝓝 0) :=
  ⟨delay193_atTop,oldFactor193_zero⟩

include scale hd aspect hg

example (ha : 0< α) (d : 0< δ) (hB : δ≤ B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) (j : ℕ) :
    ∃ b : ℝ → ℝ,Integrable b ∧ (∀ η,0≤ b η) ∧
      ∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,∀ η : ℝ,∀ t : Path191 (j+1),
        ∀ e : MarkLayout (layerPred j+3) (layerPred j+1),∀ c : Fin 2 → Bool,∀ u : RelativeStep,
        let x := X₀ β l n s η
        let y := v191 (V n s) B (η/n) x (j+1) t
        let read := fun h z => Real.sqrt n*
          (cLength (offset193 u (V n s) h e c z)/Real.sqrt (slabVolume n (m n)))
        (∀ h : ℝ,0≤ h → (∑ i ∈ range (j+1),growingWindows B n i)+h≤(B+1)*n →
          read h y≤ b η*(1+h)^(-((1:ℝ)/13))) ∧
        (¬(∃ r : Fin 2,(e (.inl r)).val<3) → read 0 y≤ b η*oldFactor193 n) ∧
        ((∃ r : Fin 2,(e (.inl r)).val<3) → ∀ T : ℝ,0≤ T →
          read 0 (late193 (V n s) B (η/n) x j t T)≤ b η*(1+T)^(-((1:ℝ)/13))) :=
  r22_193 p a scale hd aspect g hg ha d hB β l j

example (ha : 0< α) (d : 0< δ) (hB : δ≤ B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) (j : ℕ)
    (η : ℝ) (t : Path191 (j+1)) (e : MarkLayout (layerPred j+3) (layerPred j+1))
    (old : ∀ r : Fin 2,3≤(e (.inl r)).val) (c : Fin 2 → Bool) (u : RelativeStep) :
    Tendsto (fun n => if s : 3*ε n< ν^4 then
      Real.sqrt n*(cLength (offset193 u (V n s) 0 e c
        (v191 (V n s) B (η/n) (X₀ β l n s η) (j+1) t))/Real.sqrt (slabVolume n (m n)))
      else 0) atTop (𝓝 0) :=
  r22_192_old p a scale hd aspect g hg ha d hB β l j η t e
    (fun hit => let ⟨r,h⟩ := hit; (not_lt_of_ge (old r)) h) c u

example (ha : 0< α) (d : 0< δ) (hB : δ≤ B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) (j : ℕ)
    (η : ℝ) {r : ℝ} (hr : 0< r) :
    ∃ N : ℕ,∀ᶠ T in atTop,∀ n≥N,∃ s : 3*ε n< ν^4,
      ∀ t : Path191 (j+1),∀ e : MarkLayout (layerPred j+3) (layerPred j+1),
      (∃ v : Fin 2,(e (.inl v)).val<3) → ∀ c : Fin 2 → Bool,∀ u : RelativeStep,
        let x := X₀ β l n s η
        let w := paperWeights (growingWindows B n) (fun _ => 1) (η/n) j
        let y := (Real.sqrt n : ℂ)⁻¹ • layerIntegral (V n s) (growingWindows B n j)
          ((Set.Ioi T).indicator w) (u191 (V n s) B (η/n) x j t)
        Real.sqrt n*(cLength (offset193 u (V n s) 0 e c y)/Real.sqrt (slabVolume n (m n)))< r :=
  r22_192_late p a scale hd aspect g hg ha d hB β l j η hr
end

section
open SlabHeat3D.EulerSum
open scoped Matrix.Norms.L2Operator
variable {ν δ : ℝ} (p : 0< ν)

example (hd : 0< δ) : ∃ P Q : Polynomial ℝ,∀ (n M : ℕ) [NeZero M] {ε : ℝ} (a : 0≤ ε) (s : 3*ε< ν^4),
    let H := physicalHartree n M p zero_le_one a s
    let B := hartreeEnergyRoot n M p zero_le_one a s
    (∀ i j,P.natDegree< slabSteps i j → Polynomial.aeval H P i j=0) ∧
    (∀ i j,Q.natDegree< slabSteps i j → Polynomial.aeval H Q i j=0) ∧
    ‖B-Polynomial.aeval H P‖≤ δ ∧ ‖B⁻¹-Polynomial.aeval H Q‖≤ δ :=
  roots192 p hd

example (hd : 0< δ) : ∃ P : Polynomial ℝ,∀ (n M : ℕ) [NeZero M] {ε : ℝ} (a : 0≤ ε) (s : 3*ε< ν^4),
    let H := physicalHartree n M p zero_le_one a s
    (∀ i j,P.natDegree< slabSteps i j → Polynomial.aeval H P i j=0) ∧
    ‖H⁻¹-Polynomial.aeval H P‖≤ δ :=
  green192 p hd

example (n M : ℕ) [NeZero M] {ε : ℝ} (a : 0≤ ε) (s : 3*ε< ν^4) (c : Bool) (i j : Site n M) :
    newLegEntry (hartreeEnergyRoot n M p zero_le_one a s) 0 c i j =
      if c then 0 else (physicalHartree n M p zero_le_one a s)⁻¹ i j :=
  new_zero192 p a s c i j

example (hd : 0< δ) : ∃ r : ℕ,∀ (n M : ℕ) [NeZero M] {ε : ℝ} (a : 0≤ ε) (s : 3*ε< ν^4) (c : Bool),
    let B := hartreeEnergyRoot n M p zero_le_one a s
    ∃ (F : Matrix (Site n M) (Site n M) ℝ) (L : Site n M → SlabCoord (Site n M) → ℝ),
      (∀ i j,r< slabSteps i j → F i j=0) ∧
      (∀ i x,r< slabSteps i (Sum.elim id id x) → L i x=0) ∧
      (∀ v : Site n M → ℝ, (∑ i,(∑ j,(newLegEntry B 0 c i j-F i j)*v j)^2)≤ δ^2*∑ j,v j^2) ∧
      (∀ v : SlabCoord (Site n M) → ℝ, (∑ i,(∑ x,(readingRowAt B 0 c i x-L i x)*v x)^2)≤ δ^2*∑ x,v x^2) :=
  birth_rows192 p hd
end

section
open SlabHeat3D.EulerSum
open scoped Matrix.Norms.L2Operator
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {ν δ t : ℝ} (p : 0< ν)

example (n M : ℕ) [NeZero M] (B : Matrix (Site n M) (Site n M) ℝ)
    (x y : SlabCoord (Site n M)) :
    oneCoefficientFlow B t (Pi.single y 1) x=
      NormedSpace.exp (t • (energyDriftMatrix B)ᵀ) x y :=
  congrArg (fun A => A x y) (coefficient_exp192 B t)

example (hd : 0< δ) :
    ∃ r : ℕ,∀ (n M : ℕ) [NeZero M] {ε : ℝ} (a : 0≤ ε) (s : 3*ε< ν^4),
      let B := hartreeEnergyRoot n M p zero_le_one a s
      ∃ F : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ,
        (∀ x y,r< slabSteps (Sum.elim id id x) (Sum.elim id id y) → F x y=0) ∧
        ∀ v : SlabCoord (Site n M) → ℝ,
          (∑ x,(∑ y,(coefficientEntry B t x y-F x y)*v y)^2)≤ δ^2*∑ y,v y^2 := by
  obtain ⟨r,h⟩ := flow192 p t hd
  refine ⟨r,?_⟩
  intro n M _ ε a s
  obtain ⟨F,u,b⟩ := h n M a s
  exact ⟨F,u,array192 b⟩

example (n M : ℕ) [NeZero M] (B : Matrix (Site n M) (Site n M) ℝ)
    (L : Matrix (Site n M) (SlabCoord (Site n M)) ℝ) (j : Site n M) (x : SlabCoord (Site n M)) :
    oldRow192 B L j x=
      (∑ i,L j (.inl i)*siteReadingRow B⁻¹ false i x)+
      ∑ i,L j (.inr i)*siteReadingRow B⁻¹ true i x := by
  simpa only [reading_row_zero] using old_row_expand192 B L j x

example (ht : 0≤ t) (hd : 0< δ) :
    ∃ R : ℕ,∀ (n M : ℕ) [NeZero M] {ε : ℝ} (a : 0≤ ε) (s : 3*ε< ν^4)
      {k : ℕ} (e : MarkLayout (k+3) (k+1)) (r : Fin 2) (c : Fin 2 → Bool),
      let B := hartreeEnergyRoot n M p zero_le_one a s
      ∃ (F : Matrix (Site n M) (Site n M) ℝ)
        (L : Matrix (Site n M) (SlabCoord (Site n M)) ℝ),
        (∀ i j,R< slabSteps i j → F i j=0) ∧
        (∀ i x,R< slabSteps i (Sum.elim id id x) → L i x=0) ∧
        ‖F‖≤ readingScale ν ^ 2+1 ∧ ‖L‖≤ readingScale ν*forwardCost ν 1+1 ∧
        ∀ (u : RelativeStep) (X : ComplexSlots (SlabCoord (Site n M)) (k+1))
          (f : Fin (k+1)) (z : Fin (k+3)),
          (e (.inl r)).val<3 → (e (.inr f)).val<3 → z.val<3 →
          z≠e (.inl r) → z≠e (.inr f) →
          cLength (offset193 u B 0 e c (propagateSlots B t (rawRise B⁻¹ X))) /
            Real.sqrt (slabVolume n M) ≤
          cLength (mixedStack192 (rows193 n M u) B e r f z X F (oldRow192 B L)) /
            Real.sqrt (slabVolume n M)+δ*layerSize X := by
  obtain ⟨R,h⟩ := replace_rise192 p ht hd
  refine ⟨R,?_⟩
  intro n M _ ε a s k e r c
  obtain ⟨F,L,hf,hl,b,d,q⟩ := h n M a s e r c
  refine ⟨F,L,hf,hl,b,d,?_⟩
  intro u X f z hm hw hz zm zf
  apply (offset193_le _ _ _ _ _ _).trans
  have v := div_le_div_of_nonneg_right (q (rows193 n M u) X f z hm hw hz zm zf)
    (Real.sqrt_nonneg (slabVolume n M))
  rw [add_div,mul_div_assoc] at v
  exact v
end

section
open SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0< ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n< ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
variable {B : ℝ}
variable {D : ℝ} (hd : 0≤ D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ D*m n)
variable (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)

variable {α δ : ℝ}

example {t ρ : ℝ} (ht : 0≤ t) (hr : 0< ρ) :
    ∃ K : ℝ,∀ (n M : ℕ) [NeZero M] {ε : ℝ} (a : 0≤ ε) (s : 3*ε< ν^4)
      {k : ℕ} (e : MarkLayout (k+3) (k+1)) (r : Fin 2),
      (e (.inl r)).val<3 → 3≤(e (.inl (r.succAbove 0))).val →
      ∀ (u : RelativeStep) (c : Fin 2 → Bool) (X : ComplexSlots (SlabCoord (Site n M)) (k+1))
        (H : ℝ),0≤ H →
        let V := hartreeEnergyRoot n M p zero_le_one a s
        (∀ d (f : MarkLayout (k+1) d) sh b,size193 sh V 0 f b X≤ H) →
        cLength (offset193 u V 0 e c (propagateSlots V t (rawRise V⁻¹ X))) /
          Real.sqrt (slabVolume n M)≤ K*H+ρ*layerSize X := by
  obtain ⟨K,_,v⟩ := reduce192 p ht hr
  refine ⟨K,?_⟩
  intro n M _ ε a s k e r hn ho u c X H hp V b
  exact (offset193_le u V 0 e c _).trans
    (v n M a s e ⟨r,hn,ho⟩ (rows193 n M u) c X H hp b)

include scale hd aspect hg in
example (ha : 0< α) (d : 0< δ) (hB : δ≤ B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) (j : ℕ)
    (η : ℝ) (t : Path191 (j+1)) (e : MarkLayout (layerPred j+3) (layerPred j+1))
    (hj : 0< j) (old : ∃ r : Fin 2,3≤(e (.inl r)).val) (c : Fin 2 → Bool) (u : RelativeStep) :
    Tendsto (fun n => if s : 3*ε n< ν^4 then
      let x := halfSlots (totalInput (W n s) (wrappedWindow g n) (α*ε n^2) δ B η β l)
      let y := v191 (W n s) B (η/n) x (j+1) t
      Real.sqrt n*(cLength (fun z : (Fin (layerPred j+1) → SlabCoord (Site n (m n))) × Site n (m n) =>
        if ((z.2+wrapStep n (m n) u).1.val:ℤ)-z.2.1.val=u.1 then
          read193 (rows193 n (m n) u) (W n s) 0 e c y z else 0)/Real.sqrt (slabVolume n (m n)))
      else 0) atTop (𝓝 0) := by
  exact r22_192 p a scale hd aspect g hg ha d hB β l j η t e hj old c u
end

section
open SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0< ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n< ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
variable {B : ℝ}
variable {D : ℝ} (hd : 0≤ D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ D*m n)
variable (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)

variable {α δ : ℝ}
local notation "F" => fun n V (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) l η => totalInput V (wrappedWindow g n) (α*ε n^2) δ B η β l

local notation "R₀" => fun n => growingWindows B n
local notation "w" => fun n η => paperWeights (R₀ n) (fun _ => 1) (η/n)
local notation "Z₀" => fun n : ℕ => ((Real.sqrt n : ℂ)⁻¹)


variable {n M k : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord S

example (V : Matrix S S ℝ) (X : ComplexSlots J (k+3)) (i : S) (v : Fin k → J) :
    send197 V true (triple197 V (Equiv.refl _) X) (slotCons (.inr i) v)=
      ∑ z : J,∑ y : J,∑ x : J,
        ((energyPositionRow V⁻¹ i z:ℂ)*(energyPositionRow V⁻¹ i y:ℂ)*(energyPositionRow V⁻¹ i x:ℂ))*
          X (slotCons x (slotCons y (slotCons z v))) := by
  change _=triple197 V (Equiv.refl _) X v i
  simp [send197,siteReadingRow,chartEntry,apply_ite Complex.ofReal,ite_mul]

example (V : Matrix S S ℝ) (X : ComplexSlots J 6) (v : Fin 4 → J) :
    return197 V false (Equiv.refl _) X v=
      symSlots (fun u : Fin 4 → J => ∑ i,(energyPositionRow V⁻¹ i (u 0):ℂ)*
        triple197 V (Equiv.refl _) X (slotTail u) i) v := by
  change symSlots (send197 V false (triple197 V (Equiv.refl _) X)) v=_
  simp_rw [←position_site_row]
  rfl

include scale hd aspect hg in
example (ha : 0< α) (d : 0< δ) (hB : δ≤ B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) (j : ℕ)
    (η : ℝ) (hj : 0< j) :
    Tendsto (fun n => if s : 3*ε n< ν^4 then
      let V := W n s
      let x := halfSlots (F n V β l η)
      let Y := layerY V (R₀ n) (w n η) x (j+1)
      let T := kept197 V true (v191 V B (η/n) x (j+1))
      let c := ((layerPred j+3:ℕ):ℂ)*((layerPred j+2:ℕ):ℂ)*((layerPred j+1:ℕ):ℂ)
      layerSize (Z₀ n ^ j • (c • return197 V true (Equiv.refl _) Y)-
        c • ((Real.sqrt n:ℂ) • T))
      else 0) atTop (𝓝 0) := by
  exact r22_197_keep p a scale hd aspect g hg ha d hB β l j η hj

include scale hd aspect hg in
example (ha : 0< α) (d : 0< δ) (hB : δ≤ B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B)))
    (η : ℝ) :
    Tendsto (fun n => if s : 3*ε n< ν^4 then
      let V := W n s
      let x := halfSlots (F n V β l η)
      let X := nextLayerX V (R₀ n) (w n η) x 1
      let T := kept197 V false (u191 V B (η/n) x 1)
      layerSize (((-6*(Nat.choose 6 3:ℂ))*(ε n:ℂ)) • return197 V false (Equiv.refl _) X-
        ((-6*(Nat.choose 6 3:ℂ))*(ε n:ℂ)*(Real.sqrt n:ℂ)) • T)
      else 0) atTop (𝓝 0) := by
  rw [show (-6*(Nat.choose 6 3:ℂ))=(-120:ℂ) by norm_num [Nat.choose] ]
  exact r22_198_keep p a scale hd aspect g hg ha d hB β l η

example (V : Matrix S S ℝ) (b : Bool) (X : ComplexSlots J (k+3)) :
    (((k+3:ℕ):ℂ)*((k+2:ℕ):ℂ)*((k+1:ℕ):ℂ)) •
      (permWeight197 k • ∑ σ ∈ newest197 k,return197 V b σ X)=
        (6:ℂ) • return197 V b (Equiv.refl _) X := by
  simpa only [kept197,mult197,Fintype.sum_unique] using
    (kept_six197 V b (fun _ : Unit => X))

include scale hd aspect hg in
example (ha : 0< α) (d : 0< δ) (hB : δ≤ B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) (j : ℕ)
    (η : ℝ) (hj : 0< j) :
    Tendsto (fun n => if s : 3*ε n< ν^4 then
      let V := W n s
      let x := halfSlots (F n V β l η)
      let Y := layerY V (R₀ n) (w n η) x (j+1)
      let T := ∑ t,return197 V true (Equiv.refl _) (v191 V B (η/n) x (j+1) t)
      let c := ((layerPred j+3:ℕ):ℂ)*((layerPred j+2:ℕ):ℂ)*((layerPred j+1:ℕ):ℂ)
      layerSize (Z₀ n ^ j • (c • return197 V true (Equiv.refl _) Y)-
        (Real.sqrt n:ℂ) • ((6:ℂ) • T))
      else 0) atTop (𝓝 0) := by
  exact r22_197_six p a scale hd aspect g hg ha d hB β l j η hj

include scale hd aspect hg in
example (ha : 0< α) (d : 0< δ) (hB : δ≤ B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B)))
    (η : ℝ) :
    Tendsto (fun n => if s : 3*ε n< ν^4 then
      let V := W n s
      let x := halfSlots (F n V β l η)
      let X := nextLayerX V (R₀ n) (w n η) x 1
      let T := ∑ t,return197 V false (Equiv.refl _) (u191 V B (η/n) x 1 t)
      layerSize ((-120*(ε n:ℂ)) • return197 V false (Equiv.refl _) X-
        (-6*(ε n:ℂ)*(Real.sqrt n:ℂ)) • T)
      else 0) atTop (𝓝 0) := by
  exact r22_198_six p a scale hd aspect g hg ha d hB β l η
end

section
open SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0< ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n< ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
variable {B : ℝ}
variable {D : ℝ} (hd : 0≤ D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ D*m n)
variable (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)

variable {α δ : ℝ}
local notation "F" => fun n V (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) l η => totalInput V (wrappedWindow g n) (α*ε n^2) δ B η β l

local notation "R₀" => fun n => growingWindows B n
local notation "w" => fun n η => paperWeights (R₀ n) (fun _ => 1) (η/n)

variable {n M k : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord S

example (V : Matrix S S ℝ) (t : ℝ) (x y : J) :
    kernel197 V t true x y=∑ u,∑ i,
      siteReadingRow V⁻¹ true u x *
        (energyPositionRow V⁻¹ u ⬝ᵥ oneCoefficientFlow V t (energyPositionRow V⁻¹ i))^3 *
        siteReadingRow V⁻¹ true i y :=
  kernel_entry197 V t true x y

example (V : Matrix S S ℝ) (x y : J) :
    kernel197 V 0 false x y=∑ u,∑ i,
      energyPositionRow V⁻¹ u x * (energyPositionRow V⁻¹ u ⬝ᵥ energyPositionRow V⁻¹ i)^3 *
        siteReadingRow V⁻¹ true i y :=
  position_kernel198 V x y

example (V : Matrix S S ℝ) (t : ℝ) (b : Bool) (X : ComplexSlots J (k+1)) (v : Fin (k+1) → J) :
    action197 V t b X v=∑ h : Fin (k+1),∑ u : Fin (k+1) → J,
      ((∏ r,if r=h then kernel197 V t b (v r) (u r) else coefficientEntry V t (v r) (u r)):ℝ) *
        X u := by
  simp only [action197,LinearMap.sum_apply,Finset.sum_apply]
  rfl

example (V : Matrix S S ℝ) (h : Fin (k+1)) (v u : Fin (k+1) → J) :
    entry197 V 0 false h v u=∏ r,if r=h then kernel197 V 0 false (v r) (u r)
      else if v r=u r then 1 else 0 := by
  simp only [entry197,coefficient_entry_zero]

include scale hd aspect hg in
example (ha : 0< α) (d : 0< δ) (hB : δ≤ B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) (j : ℕ)
    (η : ℝ) (hj : 0< j) :
    Tendsto (fun n => if s : 3*ε n< ν^4 then
      let V := W n s
      let x := halfSlots (F n V β l η)
      let Y := layerY V (R₀ n) (w n η) x
      let D := (((layerPred j+3:ℕ):ℂ)*((layerPred j+2:ℕ):ℂ)*((layerPred j+1:ℕ):ℂ)) • return197 V true (Equiv.refl _) (Y (j+1))
      let T := ∫ t in Icc (0:ℝ) (R₀ n j),w n η j t • action197 V t true (Y j)
      layerSize (D+(6:ℂ) • T)/(Real.sqrt n)^j
      else 0) atTop (𝓝 0) := by
  exact r22_197 p a scale hd aspect g hg ha d hB β l j η hj

include scale hd aspect hg in
example (ha : 0< α) (d : 0< δ) (hB : δ≤ B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B)))
    (η : ℝ) :
    Tendsto (fun n => if s : 3*ε n< ν^4 then
      let V := W n s
      let x := halfSlots (F n V β l η)
      let X := nextLayerX V (R₀ n) (w n η) x 1
      let Y := layerY V (R₀ n) (w n η) x 1
      layerSize ((-120*(ε n:ℂ)) • return197 V false (Equiv.refl _) X-
        (6*(ε n:ℂ)) • action197 V 0 false Y)
      else 0) atTop (𝓝 0) := by
  exact r22_198_coefficient p a scale hd aspect g hg ha d hB β l η

open scoped Matrix.Norms.L2Operator

include scale hd aspect in
example (hb : 0≤ B+1) :
    ∃ C : ℝ,0≤ C ∧ IntegrableOn (fun t : ℝ => C*(1+t)^(-((7:ℝ)/6))) (Ioi 0) ∧
      ∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,
        ‖kernel197 (W n s) 0 false‖≤ C ∧
        ∀ t ∈ Icc (0:ℝ) ((B+1)*n),‖kernel197 (W n s) t true‖≤ C*(1+t)^(-((7:ℝ)/6)) := by
  exact r22_kernel_decay p a scale hd aspect hb

end

section
open SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0< ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n< ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
variable {B : ℝ}
variable {D : ℝ} (hd : 0≤ D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ D*m n)
variable (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)

variable {α δ : ℝ}
local notation "F" => fun n V (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) l η => totalInput V (wrappedWindow g n) (α*ε n^2) δ B η β l

local notation "R₀" => fun n => growingWindows B n
local notation "w" => fun n η => paperWeights (R₀ n) (fun _ => 1) (η/n)


section
variable {n M : ℕ} [NeZero M] {g₀ e : ℝ} (hg₀ : 0≤ g₀) (he : 0≤ e) (hs : 3*e< ν^4)
local notation "J" => SlabCoord (Site n M)
local notation "U" => hartreeEnergyRoot n M p hg₀ he hs
local notation "μ" => staticLaw ν g₀ e (hartreeProfile n M p hg₀ he hs)
local notation "γ" => gibbs n M ν g₀ e
local notation "E" => fun j : ℕ => Real.exp (chartExponent ν g₀ (variationExponent ν g₀)*((j:ℝ)+1)^2)

example {k : ℕ} (hk : k<6) (ne : k≠4) (u : Fin k → J) (v : Fin 6 → J) :
    derivWithin (fun t => normalizedGram U (μ t) u v) (Icc (0:ℝ) 1) 0=0 :=
  derivative_lower198 p hg₀ he hs hk ne u v

example (K : ComplexSlots J 6) (hk : ∀ σ u,K (slotPerm σ u)=K u) (u : Fin 4 → J) :
    (∑ v,((derivWithin (fun t => normalizedGram U (μ t) u v) (Icc (0:ℝ) 1) 0:ℝ):ℂ)*
      ((Real.sqrt (Nat.factorial 6:ℝ):ℂ)*K v))=
      (Real.sqrt (Nat.factorial 4:ℝ):ℂ)*
        ((-6*(Nat.choose 6 3:ℂ)*(e:ℂ))*return197 U false (Equiv.refl _) K u) := by
  rw [show (-6:ℂ)*(Nat.choose 6 3:ℂ)= -120 by norm_num [Nat.choose] ]
  exact congrFun (factor198 p hg₀ he hs K hk) u

example (h : e*E 5≤1/2) (K : ComplexSlots J 6) (hk : ∀ σ u,K (slotPerm σ u)=K u) :
    ∃ z : symmetricDegrees J 5,
      energyAppellTensor U γ K-physicalGrade p hg₀ he U K=lowerEvaluation U γ z.val ∧
      cLength (z.val-fourth198 ((-120*(e:ℂ)) • return197 U false (Equiv.refl _) K))≤
        e^2*(E 6+2*E 5*E 6)*cLength (factorialInput K) := by
  obtain ⟨z,b,_,c⟩ := projection198 p hg₀ he hs h K hk
  exact ⟨z,b,c⟩
end

include scale hd aspect hg in
example (ha : 0< α) (d : 0< δ) (hB : δ≤ B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) (η : ℝ) :
    Tendsto (fun n => if s : 3*ε n< ν^4 then
      let V := W n s
      let x := halfSlots (F n V β l η)
      let K := nextLayerX V (R₀ n) (w n η) x 1
      let Y := layerY V (R₀ n) (w n η) x 1
      let H := action197 V 0 false Y
      let f := energyAppellTensor V (gibbs n (m n) ν 1 (ε n)) K-
          physicalGrade p zero_le_one (a n) V K-
          (6*(ε n:ℂ)) • physicalGrade p zero_le_one (a n) V H
      Real.sqrt ((∫ z,‖f z‖^2 ∂gibbs n (m n) ν 1 (ε n))/slabVolume n (m n))
      else 0) atTop (𝓝 0) := by
  exact r22_198 p a scale hd aspect g hg ha d hB β l η

include scale hd aspect hg in
example (ha : 0< α) (d : 0< δ) (hB : δ≤ B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) :
    ∃ b : ℝ → ℝ,Integrable b ∧ ∀ᶠ n in atTop,∀ s : 3*ε n< ν^4,∀ η : ℝ,
      let V := W n s
      let x := halfSlots (F n V β l η)
      let K := nextLayerX V (R₀ n) (w n η) x 1
      let Y := layerY V (R₀ n) (w n η) x 1
      let H := action197 V 0 false Y
      let f := energyAppellTensor V (gibbs n (m n) ν 1 (ε n)) K-
          physicalGrade p zero_le_one (a n) V K-
          (6*(ε n:ℂ)) • physicalGrade p zero_le_one (a n) V H
      Real.sqrt ((∫ z,‖f z‖^2 ∂gibbs n (m n) ν 1 (ε n))/slabVolume n (m n))≤ b η := by
  exact r22_198_dom p a scale hd aspect g hg ha d hB β l

end

section
open SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0< ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n< ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
variable {B : ℝ}
variable {D : ℝ} (hd : 0≤ D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ D*m n)
variable (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)

variable {α δ : ℝ}
local notation "F" => fun n V (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) l η => totalInput V (wrappedWindow g n) (α*ε n^2) δ B η β l

local notation "R₀" => fun n => growingWindows B n
local notation "w" => fun n η => paperWeights (R₀ n) (fun _ => 1) (η/n)


section
variable {n M k : ℕ} [NeZero M] {g₀ e : ℝ} (hg₀ : 0≤ g₀) (he : 0≤ e) (hs : 3*e< ν^4)
local notation "J" => SlabCoord (Site n M)
local notation "U" => hartreeEnergyRoot n M p hg₀ he hs
local notation "T" => symmetricTensors J (k+3)
local notation "O" => physicalGrade p hg₀ he U

example (A : Matrix (Site n M) (Site n M) ℝ) (K : T) :
    (leadingReturn A⁻¹ K).val=
      (((k+3:ℕ):ℂ)*((k+2:ℕ):ℂ)*((k+1:ℕ):ℂ)) •
        symSlots (send197 A true (triple197 A (Equiv.refl _) K.val)) :=
  leading195 A K

example (hn : 0< n)
    (small : e*Real.exp (diagonalExponent ν g₀*(((k+3:ℕ):ℝ)+1)^4)≤1/10) (K : T) :
    ∃ Y : symmetricTensors J (k+1),
      (∃ H : T,
        (∀ Z : T,Integrable (fun x => conj (O Z.val x)*equilibriumAction ν g₀ e (O K.val) x)
            (gibbs n M ν g₀ e) ∧
          Integrable (fun x => conj (O Z.val x)*O H.val x) (gibbs n M ν g₀ e) ∧
          (∫ x,conj (O Z.val x)*equilibriumAction ν g₀ e (O K.val) x ∂gibbs n M ν g₀ e)=
            (∫ x,conj (O Z.val x)*O H.val x ∂gibbs n M ν g₀ e)) ∧
        equilibriumAction ν g₀ e (O K.val)-(e:ℂ) • O (raisedTensor U⁻¹ K).val-O H.val=O Y.val) ∧
      cLength (Y.val-(e:ℂ) • (mult197 k • return197 U true (Equiv.refl _) K.val))/
        Real.sqrt (slabVolume n M)≤
        e^2*(pairCost195 ν g₀ k*pairAtZero U⁻¹ K.val+
          e*(sizeCost195 ν g₀ k*layerSize K.val)) :=
  board195 p hg₀ he hs hn small K

end

include scale hd aspect hg in
example (ha : 0< α) (d : 0< δ) (hB : δ≤ B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) (j : ℕ) :
    Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹+ε n) atTop (𝓝 0) ∧
    ∃ b : ℝ → ℝ,Integrable b ∧ (∀ η,0≤ b η) ∧
      ∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,∀ η : ℝ,
        let V := W n s
        let x := halfSlots (F n V β l η)
        let K := slabV195 V B (η/n) x j
        let H := ((Real.sqrt n:ℂ)⁻¹)^(j+1) • layerY V (R₀ n) (w n η) x (j+1)
        ∃ Y : symmetricTensors (SlabCoord (Site n (m n))) (layerPred j+1),
          IsDescent195 p zero_le_one (a n) s K Y ∧
          cLength (Y.val-(ε n:ℂ) •
            (mult197 (layerPred j) • return197 V true (Equiv.refl _) H))/
              Real.sqrt (slabVolume n (m n))≤ ε n^2*(((Real.sqrt n)⁻¹+ε n)*b η) :=
  r22_195 p a scale hd aspect g hg ha d hB β l j

end

section
open SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Topology Interval SchwartzMap FourierTransform
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0< ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n< ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
variable {B : ℝ}
variable {D : ℝ} (hd : 0≤ D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ D*m n)
variable (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)

variable {α δ : ℝ}
local notation "F" => fun n V (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) l η => totalInput V (wrappedWindow g n) (α*ε n^2) δ B η β l

local notation "R₀" => fun n => growingWindows B n
local notation "w" => fun n η => paperWeights (R₀ n) (fun _ => 1) (η/n)


example : Local194 (m:=m) (ν:=ν) (ε:=ε) (fun _ _ => 1) := identity194

example : Local194 (fun n s => shortChart (W n s)) ∧
    Local194 (fun n s => shortChart (W n s)⁻¹) ∧
    Local194 (fun n s => (energyDriftMatrix (W n s))ᵀ) :=
  ⟨chart194 p a,inverse194 p a,drift194 p a⟩

include scale hd aspect hg in
example (ha : 0< α) (d : 0< δ) (hB : δ≤ B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) (j : ℕ) :
    ∃ b : ℝ → ℝ,Integrable b ∧ (∀ η,0≤ b η) ∧
      ∀ t : ℝ,0< t → ∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,∀ η : ℝ,
      ∀ h : Fin (layerPred j+3),∀ e : MarkLayout (layerPred j+3) (layerPred j+1),
      ∀ z : RelativeStep,∀ c : Fin 2 → Bool,
        let V := W n s
        let x := halfSlots (F n V β l η)
        let K := ((Real.sqrt n:ℂ)⁻¹)^(j+1) • layerY V (R₀ n) (w n η) x (j+1)
        let read := fun X => cLength (offset193 z V 0 e c X)/Real.sqrt (slabVolume n (m n))
        read K≤ t*b η ∧ read (driftLeg (k:=layerPred j+2) V h K)≤ t*b η := by
  obtain ⟨b,ib,bp,h⟩ := offsets194 p a scale hd aspect g hg ha d hB β l j _ (drift194 p a)
  refine ⟨b,ib,bp,?_⟩
  intro t ht
  filter_upwards [h t ht] with n z
  obtain ⟨s,u⟩ := z
  refine ⟨s,?_⟩
  intro η i e y c
  simpa only [slabV195,leg194,driftLeg,Matrix.transpose_apply] using u η i e y c

include scale hd aspect hg in
example (ha : 0< α) (d : 0< δ) (hB : δ≤ B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) (j : ℕ) :
    ∃ b : ℝ → ℝ,Integrable b ∧ (∀ η,0≤ b η) ∧
      ∀ t : ℝ,0< t → ∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,
      let V := W n s
      let T := symmetricTensors (SlabCoord (Site n (m n))) (layerPred j+3)
      ∃ (O : T →ₗ[ℂ] (Phase n (m n) → ℂ)) (E : T ≃ₗ[ℂ] T) (Q : T →ₗ[ℂ] T),
        DiagonalGradeEstimate V ν 1 (ε n) (radius195 ν 1 (layerPred j)) O E Q ∧
        ∀ η : ℝ,∃ Z : T,
          let x := halfSlots (F n V β l η)
          let K := ((Real.sqrt n:ℂ)⁻¹)^(j+1) • layerY V (R₀ n) (w n η) x (j+1)
          Z.val=(fun y => ∑ q : LegPair (layerPred j+3),twoLegAction V⁻¹ q
            (fun z => ∑ h ∈ q.val,driftLeg V h K z) y) ∧
          layerSize Z.val≤ t*b η ∧
          cLength ((3*(ε n:ℂ)) • ((E Z).val-Z.val))/Real.sqrt (slabVolume n (m n))≤
            ε n^2*(t*b η) :=
  gram_product194 p a scale hd aspect g hg ha d hB β l j

open Classical
variable {n M k l : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)

example (le : k≤ l) (q : Finpartition (Finset.univ : Finset (Fin k ⊕ Fin l)))
    (h : q ∈ crossingPartitions (leftLabels (Fin k) (Fin l)) Finset.univ) :
    (¬∃ b ∈ q.parts,∃ i j : Fin l,i≠j ∧ Sum.inr i ∈ b ∧ Sum.inr j ∈ b) ↔
      k=l ∧ ∀ b ∈ q.parts,b.card=2 :=
  blocks194 h le

include p in
example {e : ℝ} (he : 0≤ e) (hs : 3*e< ν^4) (le : k≤ l) (x : Fin k → J) (y : Fin l → J) :
    let μ := gibbs n M ν 1 e
    let S := crossingPartitions (leftLabels (Fin k) (Fin l)) Finset.univ
    let f := fun q : Finpartition (Finset.univ : Finset (Fin k ⊕ Fin l)) =>
      ∏ b ∈ q.parts,jointCumulant μ (fun i z => energyChart 1 z (Sum.elim x y i)) b
    (∫ z,rawAppell μ x z*rawAppell μ y z ∂μ)=
      (if k=l then ∑ q ∈ S with (∀ b ∈ q.parts,b.card=2),f q else 0)+
      ∑ q ∈ S with twoInputs194 q,f q :=
  split194 p he hs le x y

end

section
open SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Topology Interval SchwartzMap FourierTransform
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0< ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n< ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
variable {B : ℝ}
variable {D : ℝ} (hd : 0≤ D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ D*m n)
variable (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)

variable {α δ : ℝ}
local notation "F" => fun n V (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) l η => totalInput V (wrappedWindow g n) (α*ε n^2) δ B η β l


include scale hd aspect hg in
example (ha : 0< α) (d : 0< δ) (hB : δ≤ B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) (j : ℕ) :
    ∃ b : ℝ → ℝ,Integrable b ∧ (∀ η,0≤ b η) ∧
      ∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,∀ η : ℝ,
        let V := W n s
        let μ := gibbs n (m n) ν 1 (ε n)
        let K := (slabV195 V B (η/n) (halfSlots (F n V β l η)) j).val
        let Z := ((ε n)^2)⁻¹ • (cov194 V μ-1)
        layerSize (pairAction194 V μ K-K-(ε n:ℂ)^2 • (∑ h,leg194 Z h K))≤ ε n^4*b η ∧
        layerSize ((∑ h,slicedPair194 V μ h K)-pairAction194 V μ (harmonicAction V K)-
          (ε n:ℂ)^2 • (-(∑ h,leg194 (Z*(energyDriftMatrix V)ᵀ) h K)))≤ ε n^4*b η :=
  physical_pair194 p a scale hd aspect g hg ha d hB β l j

open Classical
variable {n M k : ℕ} [NeZero M] {e : ℝ} (he : 0≤ e) (hs : 3*e< ν^4)
local notation "J" => SlabCoord (Site n M)
local notation "U" => hartreeEnergyRoot n M p zero_le_one he hs
local notation "μ₀" => gibbs n M ν 1 e

example (x y : Fin k → J) :
    let S := crossingPartitions (leftLabels (Fin k) (Fin k)) Finset.univ
    let f := fun q : Finpartition (Finset.univ : Finset (Fin k ⊕ Fin k)) =>
      ∏ b ∈ q.parts,jointCumulant μ₀ (fun i z => energyChart U z (Sum.elim x y i)) b
    (∫ z,energyAppell U μ₀ x z*energyAppell U μ₀ y z ∂μ₀)=
      (∑ q ∈ S with (∀ b ∈ q.parts,b.card=2),f q)+
      ∑ q ∈ S with (∃ b ∈ q.parts,∃ i j : Fin k,i≠j ∧ Sum.inr i ∈ b ∧ Sum.inr j ∈ b),f q :=
  by
    intro S f
    refine (energy_split194 p he hs x y).trans (congrArg₂ (· + ·) rfl ?_)
    unfold otherGram194
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext q
    simp only [Finset.mem_filter,twoInputs194,S]

example {K : ComplexSlots J k} (hk : ∀ σ y,K (slotPerm σ y)=K y) (x : Fin k → J) :
    (k.factorial:ℂ)⁻¹ * (∑ y,(pairGram194 U μ₀ x y:ℂ)*K y)=
      ∑ y,((∏ i,∫ z,energyChart U z (x i)*energyChart U z (y i) ∂μ₀ : ℝ):ℂ)*K y :=
  normalized194 p he U hk x

example : e^2 • star194 U ν e=cov194 U μ₀-1 ∧ ‖star194 U ν e‖≤ forceGapCost ν :=
  ⟨scale194 p he hs,star_norm194 p he hs⟩

example (h : Fin (k+1)) {K : ComplexSlots J (k+1)} (hk : ∀ σ y,K (slotPerm σ y)=K y)
    (x : Fin (k+1) → J) :
    (k.factorial:ℂ)⁻¹ * (∑ y,(pairGram194 U μ₀ (x ∘ h.succAbove) y:ℂ)*
      driftLeg U h K (insertLeg h (x h) y))=
      partial194 (cov194 U μ₀-1) (Finset.univ.erase h) (driftLeg U h K) x :=
  congrFun (omitted194 p he hs h hk) x

end

section
open SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Topology Interval SchwartzMap FourierTransform
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0< ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n< ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
variable {B : ℝ}
variable {D : ℝ} (hd : 0≤ D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ D*m n)
variable (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)

variable {α δ : ℝ}
local notation "F" => fun n V (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) l η => totalInput V (wrappedWindow g n) (α*ε n^2) δ B η β l



include scale hd aspect hg in
example (ha : 0< α) (d : 0< δ) (hB : δ≤ B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) (j : ℕ) :
    ∃ b : ℝ → ℝ,Integrable b ∧ (∀ η,0≤ b η) ∧
      ∀ t : ℝ,0< t → ∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,∀ η : ℝ,
        let V := W n s
        let μ := gibbs n (m n) ν 1 (ε n)
        let K := (slabV195 V B (η/n) (halfSlots (F n V β l η)) j).val
        let G := fun x y : Fin (layerPred j+3) → SlabCoord (Site n (m n)) =>
          (∫ z,energyAppell V μ x z*energyAppell V μ y z ∂μ)/((layerPred j+3).factorial:ℝ)
        layerSize ((fun x => ∑ y,(G x y:ℂ)*K y)-K-
          ((-3:ℂ)*ε n) • (fun x => ∑ t : LegPair (layerPred j+3),twoLegAction V⁻¹ t K x)-
          (ε n:ℂ)^2 • (∑ h,leg194 (star194 V ν (ε n)) h K))≤ ε n^2*(t*b η) := by
  have w := pure194 p a scale hd aspect g hg ha d hB β l j
  unfold act194 normalizedGram at w
  simp only [diagonal_gram_scale] at w
  exact w

include scale hd aspect hg in
example (ha : 0< α) (d : 0< δ) (hB : δ≤ B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) (j : ℕ)
    (k : ℕ) (lt : k< layerPred j+3) :
    ∃ b : ℝ → ℝ,Integrable b ∧ (∀ η,0≤ b η) ∧
      ∀ t : ℝ,0< t → ∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,∀ η : ℝ,
      ∀ h : Fin (layerPred j+3),
        let V := W n s
        let μ := gibbs n (m n) ν 1 (ε n)
        let K := (slabV195 V B (η/n) (halfSlots (F n V β l η)) j).val
        let G := fun (x : Fin k → SlabCoord (Site n (m n)))
          (y : Fin (layerPred j+3) → SlabCoord (Site n (m n))) =>
            ∫ z,energyAppell V μ x z*energyAppell V μ y z ∂μ
        layerSize (fun x => ∑ y,(G x y:ℂ)*K y)≤ ε n*(t*b η) ∧
        layerSize (fun x => ∑ y,(G x y:ℂ)*driftLeg V h K y)≤ ε n*(t*b η) :=
  lower194 p a scale hd aspect g hg ha d hB β l j k lt

variable {n M k l : ℕ} [NeZero M] {e : ℝ} (he : 0≤ e) (hs : 3*e< ν^4)
local notation "J" => SlabCoord (Site n M)
local notation "U" => hartreeEnergyRoot n M p zero_le_one he hs
local notation "μ₀" => gibbs n M ν 1 e

example {K : ComplexSlots J k} (hk : ∀ σ y,K (slotPerm σ y)=K y) :
    act194 (normalizedGram U μ₀) K=pairAction194 U μ₀ K+
      ((-3:ℂ)*e) • (fun x => ∑ t : LegPair k,twoLegAction U⁻¹ t K x)+
        (k.factorial:ℂ)⁻¹ • multi194 p he hs k true K :=
  same_action194 p he hs hk

example (lt : k< l) (K : ComplexSlots J l) :
    multi194 p he hs k false K=act194 (energyAppellGram U μ₀) K :=
  lower_action194 p he hs lt K

include p he hs in
example {q : Finpartition (Finset.univ : Finset (Fin k ⊕ Fin l))}
    (hq : q ∈ crossingPartitions (leftLabels (Fin k) (Fin l)) Finset.univ)
    {b : Finset (Fin k ⊕ Fin l)} (hb : b ∈ q.parts)
    {i j : Fin l} (hi : Sum.inr i ∈ b) (hj : Sum.inr j ∈ b) (R : ℝ) :
    ArrayOperatorBound (fun (x : Fin k → J) (y : Fin l → J) =>
      if R≤ slabDistance (componentSite (y i)) (componentSite (y j)) then
        let f := rawPart194 p he hs q (Sum.elim x y)
        f 1-f 0-derivWithin f (Set.Icc (0:ℝ) 1) 0
      else 0) (e^2*(Real.exp (-rate194 ν (k+l)*R)*tailBudget194 ν q)) := by
  have w := schur194 (n:=n) (M:=M) p he hs hq hb hi hj true R
  rw [card_univ,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at w
  exact w

end

section
open SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Topology Interval SchwartzMap FourierTransform
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0< ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n< ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
variable {B : ℝ}
variable {D : ℝ} (hd : 0≤ D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ D*m n)
variable (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)

variable {α δ : ℝ}
local notation "F" => fun n V (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) l η => totalInput V (wrappedWindow g n) (α*ε n^2) δ B η β l

include scale hd aspect hg in
example (ha : 0< α) (d : 0< δ) (hB : δ≤ B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) (j : ℕ) :
    ∃ b : ℝ → ℝ,Integrable b ∧ (∀ η,0≤ b η) ∧
      ∀ t : ℝ,0< t → ∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,∀ η : ℝ,
        let V := W n s
        let μ := gibbs n (m n) ν 1 (ε n)
        let K := (slabV195 V B (η/n) (halfSlots (F n V β l η)) j).val
        let T := symmetricTensors (SlabCoord (Site n (m n))) (layerPred j+3)
        ∀ Y : T,Y.val=K ∨ Y.val=harmonicAction V K →
          let f := energyAppellTensor V μ Y.val-physicalGrade p zero_le_one (a n) V Y.val
          let R := ε n*(t*b η)
          (Integrable (fun x => ‖f x‖^2) μ ∧
            (∫ x,‖f x‖^2 ∂μ)/slabVolume n (m n)≤8*R^2 ∧
            (∀ i,energyPartial V⁻¹ i f ∈ phasePolys n (m n) (layerPred j+2-1) ∧
              Integrable (fun x => ‖energyPartial V⁻¹ i f x‖^2) μ) ∧
            (∑ i,∫ x,‖energyPartial V⁻¹ i f x‖^2 ∂μ)/slabVolume n (m n)≤
              8*((layerPred j+2:ℕ):ℝ)*R^2) ∧
          ∀ r o E q,DiagonalGradeEstimate V ν 1 (ε n) r o E q →
            layerSize ((E Y).val-(fun x => ∑ y,
              (((∫ z,energyAppell V μ x z*energyAppell V μ y z ∂μ)/
                ((layerPred j+3).factorial:ℝ):ℝ):ℂ)*Y.val y))≤ ε n^2*(t*b η) := by
  have w := physical_projection194 p a scale hd aspect g hg ha d hB β l j
  unfold act194 normalizedGram at w
  simp only [diagonal_gram_scale] at w
  exact w

include scale hd aspect hg in
example (ha : 0< α) (d : 0< δ) (hB : δ≤ B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) (j : ℕ) :
    ∃ b : ℝ → ℝ,Integrable b ∧ (∀ η,0≤ b η) ∧
      ∀ t : ℝ,0< t → ∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,
      let V := W n s
      let μ := gibbs n (m n) ν 1 (ε n)
      let T := symmetricTensors (SlabCoord (Site n (m n))) (layerPred j+3)
      ∃ (O : T →ₗ[ℂ] (Phase n (m n) → ℂ)) (E : T ≃ₗ[ℂ] T) (Q : T →ₗ[ℂ] T),
        DiagonalGradeEstimate V ν 1 (ε n) (radius195 ν 1 (layerPred j)) O E Q ∧
        ∀ η : ℝ,let K := (slabV195 V B (η/n) (halfSlots (F n V β l η)) j).val
        ∃ Y Z : T,Y.val=harmonicAction V K ∧ Z.val=selectedDrift V V⁻¹ K ∧
          layerSize Z.val≤ t*b η ∧
          layerSize ((3*(ε n:ℂ)) • ((E Z).val-Z.val))≤ ε n^2*(t*b η) ∧
          layerSize ((∑ h,slicedPair194 V μ h K)+((-3:ℂ)*ε n) • allPairs V⁻¹ Y.val-
            (E Y).val-(ε n:ℂ)^2 •
              (-∑ h,leg194 (star194 V ν (ε n)*(energyDriftMatrix V)ᵀ) h K))≤ ε n^2*(t*b η) :=
  physical_return194 p a scale hd aspect g hg ha d hB β l j

end

section
open SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Topology Interval SchwartzMap FourierTransform
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0< ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n< ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
variable {B : ℝ}
variable {D : ℝ} (hd : 0≤ D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ D*m n)
variable (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)

variable {α δ : ℝ}
local notation "F" => fun n V (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) l η => totalInput V (wrappedWindow g n) (α*ε n^2) δ B η β l

include scale hd aspect hg in
example (ha : 0< α) (d : 0< δ) (hB : δ≤ B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) (j : ℕ) :
    ∃ b : ℝ → ℝ,Integrable b ∧ (∀ η,0≤ b η) ∧
      ∀ t : ℝ,0< t → ∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,∀ η : ℝ,
        let V := W n s
        let μ := gibbs n (m n) ν 1 (ε n)
        let K := (slabV195 V B (η/n) (halfSlots (F n V β l η)) j).val
        let f := fun i => energyAppellTensor V μ (fun y => K (slotCons i y))-
          physicalGrade p zero_le_one (a n) V (fun y => K (slotCons i y))
        (∀ i,Integrable (fun x => ‖f i x‖^2) μ) ∧
        (∑ i,∫ x,‖f i x‖^2 ∂μ)/slabVolume n (m n)≤8*(ε n*(t*b η))^2 :=
  physical_slice_projection194 p a scale hd aspect g hg ha d hB β l j

include scale hd aspect hg in
example (ha : 0< α) (d : 0< δ) (hB : δ≤ B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) (j : ℕ) :
    ∃ b : ℝ → ℝ,Integrable b ∧ (∀ η,0≤ b η) ∧
      ∀ t : ℝ,0< t → ∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,∀ η : ℝ,
        let V := W n s
        let μ := gibbs n (m n) ν 1 (ε n)
        let K := (slabV195 V B (η/n) (halfSlots (F n V β l η)) j).val
        let O := physicalGrade (k:=layerPred j+2) p zero_le_one (a n) V
        let A := fun X i => energyAppellTensor V μ (headSlices (k:=layerPred j+2) X i)
        ∀ H : symmetricTensors (SlabCoord (Site n (m n))) (layerPred j+3),
          ‖(∫ x,conj (O H.val x)*equilibriumAction ν 1 (ε n) (O K) x ∂μ)-
            ((layerPred j+3:ℕ):ℂ)^2*(∑ r,∑ i,(energyDriftMatrix V r i:ℂ)*
              (∫ x,conj (A H.val i x)*A K r x ∂μ))‖/slabVolume n (m n)≤
            ε n^2*(t*b η)*layerSize H.val :=
  physical_cross194 p a scale hd aspect g hg ha d hB β l j

include scale hd aspect hg in
example (ha : 0< α) (d : 0< δ) (hB : δ≤ B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) (j : ℕ) :
    ∃ b : ℝ → ℝ,Integrable b ∧ (∀ η,0≤ b η) ∧
      ∀ t : ℝ,0< t → ∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,
      let V := W n s
      let μ := gibbs n (m n) ν 1 (ε n)
      let T := symmetricTensors (SlabCoord (Site n (m n))) (layerPred j+3)
      ∃ (O : T →ₗ[ℂ] (Phase n (m n) → ℂ)) (Q : T →ₗ[ℂ] T),
        (∀ Y,IsGibbsGrade V μ Y.val (O Y)) ∧
        (∀ Y Z,IsDiagonalOutput ν 1 (ε n) O Y Z ↔ Z=Q Y) ∧
        (∀ H Y, (∫ x,conj (O H x)*equilibriumAction ν 1 (ε n) (O Y) x ∂μ)=
          (∫ x,conj (O H x)*O (Q Y) x ∂μ)) ∧
        ∀ η : ℝ,
          let K := slabV195 V B (η/n) (halfSlots (F n V β l η)) j
          let X : ComplexSlots (SlabCoord (Site n (m n))) (layerPred j+3) :=
            ((Real.sqrt n:ℂ)⁻¹)^(j+1) •
              (show ComplexSlots (SlabCoord (Site n (m n))) (layerPred j+3) from
                layerY V (growingWindows B n)
                  (paperWeights (growingWindows B n) (fun _ => 1) (η/n))
                (halfSlots (F n V β l η)) (j+1))
          let Dstar := ((ε n)^2)⁻¹ •
            ((Matrix.of fun i r => ∫ x,energyChart V x i*energyChart V x r ∂μ)-1)
          let P := fun y => ∑ z : LegPair (layerPred j+3),twoLegAction V⁻¹ z
            (fun w => ∑ h ∈ z.val,driftLeg V h X w) y
          let M := -∑ h,leg194 (Dstar*(energyDriftMatrix V)ᵀ) h X
          let err := (Q K).val-harmonicAction V X-(3*(ε n:ℂ)) • P-(ε n:ℂ)^2 • M
          Real.sqrt (∑ y,‖err y‖^2)/Real.sqrt (slabVolume n (m n))≤ ε n^2*(t*b η) := by
  obtain ⟨b,ib,bp,w⟩ := physical_diagonal194 p a scale hd aspect g hg ha d hB β l j
  refine ⟨b,ib,bp,fun t ht => ?_⟩
  filter_upwards [w t ht] with n h
  obtain ⟨s,O,_,Q,diag,err⟩ := h
  exact ⟨s,O,Q,diag.grade,diag.projection,
    fun H Y => ((diag.projection Y (Q Y)).mpr rfl H).2.2,err⟩

end

section
open SlabHeat3D.EulerSum Filter Finset
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

-- R22 (196), one fixed averaging interval on the real source.
example {n M k : ℕ} [NeZero M] {ν ε B R L : ℝ} (p : 0< ν) (a : 0≤ ε)
    (s : 3*ε< ν^4) (hn : 0< n) (ξ : ℝ) (hb : 0≤ B) (hr : 0< R) (hk : 2≤ k)
    (sm : ε*Real.exp (fullGradeExponent ν 1*(((k+3:ℕ):ℝ)+1)^4)≤1/10)
    (x : symmetricTensors (SlabCoord (Site n M)) (k+1))
    (h : layerSize x.val≤ L) :
    let U := hartreeEnergyRoot n M p zero_le_one a s
    let F := fun X => sourceRead ν 1 ε (B*n) ξ (physicalGrade p zero_le_one a U X)
    ‖F x.val-F ((R:ℂ)⁻¹ • layerIntegral U R (portPhase ξ) x.val)‖≤
      Real.sqrt (1/((n:ℝ)+1))*(Real.sqrt (2*((k+1).factorial:ℝ))*(R*L))+
      ε*(Real.sqrt B*(Real.sqrt (2*((k+3).factorial:ℝ))*
        (((k:ℝ)+1)*Real.sqrt ((1/ν^2)^3)*(R*L))))+
      Real.sqrt B*(Real.exp (fullGradeExponent ν 1*(((k+3:ℕ):ℝ)+1)^4)*
        (ε*(readingScale ν^2*(R*L))+ε^2*(R*L))) :=
  source196 p a s hn ξ hb hr hk sm x h

-- Keep the two returned positions, either shifted component, the
-- original physical volume and an arbitrary square-summable tail.
example {m : ℕ → ℕ} [∀ n,NeZero (m n)] {k : ℕ} {ν ℓ B D C L : ℝ}
    (p : 0< ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hd : 0≤ D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ D*m n)
    (hb : 0≤ B) (η : ℝ)
    (y : ∀ n,Site n (m n) → Site n (m n)) (c : ℕ → Bool)
    (w : ∀ n,3*ε n< ν^4 → Site n (m n) → ℂ)
    (H : ∀ n,3*ε n< ν^4 → Site n (m n) → ComplexSlots (SlabCoord (Site n (m n))) k)
    (hp : 0≤ C)
    (b : ∀ᶠ n in atTop,∀ s,(∀ i,‖w n s i‖≤ C) ∧
      (∑ i,∑ v,‖H n s i v‖^2)/slabVolume n (m n)≤ L) :
    Tendsto (fun n => if s : 3*ε n< ν^4 then
      let U := hartreeEnergyRoot n (m n) p zero_le_one (a n) s
      let Q := siteReadingRow U⁻¹ false
      let X := symSlots (∑ i,attachLeg (Q i) (attachLeg (Q i)
        (attachLeg (siteReadingRow U⁻¹ (c n) (y n i)) (w n s i • H n s i))))
      sourceRead ν 1 (ε n) (B*n) (η/n) (physicalGrade p zero_le_one (a n) U X)
      else 0) atTop (𝓝 0) :=
  weighted_offset196 p a scale hd aspect hb η y c w H hp b

end

section
open SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Topology Interval SchwartzMap FourierTransform
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0< ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n< ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
variable {B : ℝ}
variable {D : ℝ} (hd : 0≤ D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ D*m n)
variable (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)

variable {α δ : ℝ}
local notation "F" => fun n V (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) l η => totalInput V (wrappedWindow g n) (α*ε n^2) δ B η β l


local notation "x₀" => fun n s β l η => halfSlots (F n (W n s) β l η)

-- R22 (196), including the original layer power and the common frequency majorant.
include scale hd aspect hg in
example (ha : 0< α) (d : 0< δ) (hB : δ≤ B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) (j : ℕ) (hj : 0< j) :
    let r := fun n η => if s : 3*ε n< ν^4 then
      let U := W n s
      let R := growingWindows B n
      let y := layerY U R (paperWeights R (fun _ => 1) (η/n)) (x₀ n s β l η) (j+1)
      sourceRead ν 1 (ε n) (B*n) (η/n) (physicalGrade p zero_le_one (a n) U
        ((3*(Real.sqrt n:ℂ)) • selectedDrift U U⁻¹ (((Real.sqrt n:ℂ)⁻¹)^(j+1) • y)))
      else 0
    (∀ η,Tendsto (fun n => r n η) atTop (𝓝 0)) ∧
      ∃ b : ℝ → ℝ,Integrable b ∧ (∀ η,0≤ b η) ∧
        ∀ᶠ n in atTop,∀ η,‖r n η‖≤ b η :=
  r22_196 p a scale hd aspect g hg ha d hB β l j hj

-- The same contribution in the signed integral before (199).
include scale hd aspect hg in
example (ha : 0< α) (d : 0< δ) (hB : δ≤ B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) (j : ℕ) (hj : 0< j)
    (hl : 0<ℓ) (inv : MatchesTime ℓ B β) :
    let r := fun n η => if s : 3*ε n< ν^4 then
      let U := W n s
      let R := growingWindows B n
      let y := layerY U R (paperWeights R (fun _ => 1) (η/n)) (x₀ n s β l η) (j+1)
      sourceRead ν 1 (ε n) (B*n) (η/n) (physicalGrade p zero_le_one (a n) U
        ((3*(ε n:ℂ)^j) • selectedDrift U U⁻¹ y))
      else 0
    (∀ᶠ n in atTop,Integrable (r n)) ∧
      Tendsto (fun n => ∫ η,r n η) atTop (𝓝 0) :=
  discard_integral196 p a scale hd aspect g hg ha d hB β l j hj hl inv

end

section
open SlabHeat3D.EulerSum
open Finset Filter MeasureTheory Set PacketTopology Fin.CommRing
open scoped Topology SchwartzMap FourierTransform
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

-- Expand the retained pairing on one board, including the last descent.
example {n M : ℕ} [NeZero M] {ν ε : ℝ} (p : 0< ν) (a : 0≤ ε) (s : 3*ε< ν^4)
    (B η : ℝ) (L : ℕ) (x : ComplexSlots (SlabCoord (Site n M)) 2) :
    let U := hartreeEnergyRoot n M p zero_le_one a s
    let R := growingWindows B n
    let w := paperWeights R (fun _ => 1) (η/n)
    let Y := layerY U R w x
    let X := nextLayerX U R w x
    let read := sourceRead (M:=M) ν 1 ε (B*n) (η/n)
    paper199 p a s B L η x=
      6*(ε:ℂ)*read (physicalGrade p zero_le_one a U (action197 U 0 false (Y 1)))+
      ∑ i ∈ range (L-1),
        let j := i+1
        let y : ComplexSlots (SlabCoord (Site n M)) (layerPred j+3) := Y (j+1)
        (ε:ℂ)^i*(read (physicalGrade p zero_le_one a U
          (layerMean U (R j) (η/n) (X j)+(ε:ℂ)^2 •
            massShift194 (star194 U ν ε) U y))-
          6*(ε:ℂ)*read (physicalGrade p zero_le_one a U
            (∫ t in Set.Icc (0:ℝ) (R j),w j t • action197 U t true (Y j)))) :=
  by intros; rfl

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0< ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
variable {B D : ℝ} (hd : 0≤ D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ D*m n)
variable (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1) (hl : 0<ℓ) {α δ : ℝ}

-- R22 (200) on the full weighted input, including the genuine Appell start.
include scale hd aspect hg hl in
example (ha : 0< α) (d : 0< δ) (hB : δ≤ B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (inv : MatchesTime ℓ B β)
    (l : List (FixedProduct (ℓ*B))) :
    let U := fun n (s : 3*ε n< ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
    let x := fun n s η => halfSlots
      (totalInput (U n s) (wrappedWindow g n) (α*ε n^2) δ B η β l)
    let A := fun n η => if s : 3*ε n< ν^4 then
      let R := growingWindows B n
      let K := nextLayerX (U n s) R (paperWeights R (fun _ => 1) (η/n)) (x n s η) 1
      sourceRead ν 1 (ε n) (B*n) (η/n)
        (energyAppellTensor (U n s) (gibbs n (m n) ν 1 (ε n)) K)
      else 0
    let V := fun L n η => if s : 3*ε n< ν^4 then
      paper199 p (a n) s B L η (x n s η) else 0
    (∀ᶠ L in atTop,∀ᶠ n in atTop,Integrable (A n) ∧ Integrable (V L n)) ∧
    (∀ᶠ L in atTop,IsBoundedUnder (· ≤ ·) atTop
      (fun n => ‖∫ η,A n η-V L n η‖)) ∧
    Tendsto (fun L => limsup (fun n => ‖∫ η,A n η-V L n η‖) atTop)
      atTop (𝓝 0) :=
  r22_200 p a scale hd aspect g hg hl ha d hB β inv l

end

section
open SlabHeat3D.EulerSum
open Finset Filter MeasureTheory Set PacketTopology Fin.CommRing
open scoped Topology SchwartzMap FourierTransform
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0< ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n< ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
variable {B : ℝ}
variable {D : ℝ} (hd : 0≤ D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ D*m n)
variable (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)

variable {α δ : ℝ}
local notation "F" => fun n V (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) l η => totalInput V (wrappedWindow g n) (α*ε n^2) δ B η β l

local notation "Iₙ" => fun n => Site n (m n)
local notation "Jₙ" => fun n => SlabCoord (Iₙ n)

include scale hd aspect hg

-- R23 (201) on the two unweighted inputs. Test the dual on ordered tensors.
example (hb : 0< B) (u : FixedProduct (ℓ*B)) (j : ℕ) :
    ∃ C L : ℝ,0≤ C ∧ 0≤ L ∧
      ∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,∀ η : ℝ,
        let A := W n s
        let V := fun f => ((Real.sqrt n:ℂ)⁻¹)^(j+1) • layerY A (growingWindows B n)
          (paperWeights (growingWindows B n) (fun _ => 1) (η/n)) (halfSlots f) (j+1)
        let y := V (faceHessian A (η/n))
        let v := V (productInput A (wrappedWindow g n) B η u)
        (∀ x : ComplexSlots (Jₙ n) (layerPred j+3),
          ‖sourceRead ν 1 (ε n) (B*n) (η/n)
            (physicalGrade p zero_le_one (a n) A (symSlots x))‖≤ L*layerSize x ∧
          ‖sourceRead ν 1 (ε n) (B*n) (η/n)
            (physicalGrade p zero_le_one (a n) A (symSlots (harmonicAction A x)))‖≤
              ((Real.sqrt n)⁻¹+|η/n|)*(L*layerSize x)) ∧
        (layerSize y≤ C ∧ layerSize (harmonicAction A y)≤((Real.sqrt n)⁻¹+|η/n|)*C) ∧
        (layerSize v≤ C ∧ layerSize (harmonicAction A v)≤((Real.sqrt n)⁻¹+|η/n|)*C) :=
  r23_201 p a scale hd aspect g hg hb u j

-- Recombine the clocks. The integrable majorant scales the tensor alone.
example (ha : 0< α) (d : 0< δ) (hB : δ≤ B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) (j : ℕ) :
    ∃ b : ℝ → ℝ,Integrable b ∧ (∀ η,0≤ b η) ∧ ∃ L : ℝ,0≤ L ∧
      ∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,∀ η : ℝ,
        let A := W n s
        let v := (slabV195 A B (η/n) (halfSlots (F n A β l η)) j).val
        (∀ x : ComplexSlots (Jₙ n) (layerPred j+3),
          ‖sourceRead ν 1 (ε n) (B*n) (η/n)
            (physicalGrade p zero_le_one (a n) A (symSlots x))‖≤ L*layerSize x ∧
          ‖sourceRead ν 1 (ε n) (B*n) (η/n)
            (physicalGrade p zero_le_one (a n) A (symSlots (harmonicAction A x)))‖≤
              ((Real.sqrt n)⁻¹+|η/n|)*(L*layerSize x)) ∧
        layerSize v≤ b η ∧ layerSize (harmonicAction A v)≤((Real.sqrt n)⁻¹+|η/n|)*b η :=
  r23_201_total p a scale hd aspect g hg ha d hB β l j

end

section
open SlabHeat3D.EulerSum
open Finset Filter MeasureTheory Set PacketTopology Fin.CommRing
open scoped Matrix Matrix.Norms.L2Operator Topology SchwartzMap FourierTransform
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0< ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n< ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
variable {B : ℝ}
variable {D : ℝ} (hd : 0≤ D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ D*m n)
variable (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)

variable {α δ : ℝ}
local notation "F" => fun n V (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) l η => totalInput V (wrappedWindow g n) (α*ε n^2) δ B η β l

local notation "Iₙ" => fun n => Site n (m n)
local notation "Jₙ" => fun n => SlabCoord (Iₙ n)

include scale hd aspect hg

-- R23 (202) with the untouched index inserted at its original position.
example (ha : 0< α) (d : 0< δ) (hB : δ≤ B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) (j : ℕ)
    (η R : ℝ) {r : ℝ} (hr : 0< r) :
    ∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,∀ t ∈ Icc (0:ℝ) R,∀ h : Fin (layerPred j+3),
      let A := W n s
      let x := (slabV195 A B (η/n) (halfSlots (F n A β l η)) j).val
      layerSize ((fun v => propagateSlots A t
        (fun w => x (h.insertNth (v h) w)) (h.removeNth v))-
        (fun v => ∑ i,(coefficientEntry A t i (v h):ℂ)*x (Function.update v h i)))< r :=
  r23_202_total p a scale hd aspect g hg ha d hB β l j η R hr

-- R23 (203) applied in (199). Expand the actual static, return and
-- local matrix terms, with the next window, the right adjoint and ε^l.
variable (hl : 0<ℓ)
include hl in
example (ha : 0< α) (d : 0< δ) (hB : δ≤ B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (inv : MatchesTime ℓ B β)
    (l : List (FixedProduct (ℓ*B))) (j : ℕ) :
    let f := fun n η => if s : 3*ε n< ν^4 then
      let A := W n s
      let R := growingWindows B n
      let w := paperWeights R (fun _ => 1) (η/n)
      let y : ComplexSlots (Jₙ n) (layerPred j+3) :=
        layerY A R w (halfSlots (F n A β l η)) (j+1)
      let read := fun v : ComplexSlots (Jₙ n) (layerPred j+3) =>
        sourceRead ν 1 (ε n) (B*n) (η/n) (physicalGrade p zero_le_one (a n) A v)
      let D := (6:ℝ) • kernel197 A 0 false-(6:ℝ) •
        (∫ t in Icc (0:ℝ) ((B+1)*n),kernel197 A t true*(propMatrix192 A t)ᵀ)
      (ε n:ℂ)^(j+1)*((if j=0 then 6*read (action197 A 0 false y)
        else read (massShift194 (star194 A ν (ε n)) A y))-
        6*read (∫ t in Icc (0:ℝ) (R (j+1)),w (j+1) t • action197 A t true y)-
        read (∑ h,leg194 D h y))
      else (0:ℂ)
    (∀ᶠ n in atTop,Integrable (f n)) ∧ Tendsto (fun n => ∫ η,f n η) atTop (𝓝 0) := by
  intro f
  apply (r23_203 p a scale hd aspect g hg hl ha d hB β inv l j).congr (g:=f)
  filter_upwards [fourth_boards p a scale] with n q
  intro η
  simp only [f,dif_pos q.1]
  exact paired_eq203 p (a n) q.1 q.2 (d.le.trans hB) η _ j

end

section
open SlabHeat3D.EulerSum
open Finset Filter MeasureTheory Set PacketTopology Fin.CommRing
open scoped Matrix Matrix.Norms.L2Operator Topology SchwartzMap FourierTransform
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0< ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n< ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
variable {B : ℝ}
variable {D : ℝ} (hd : 0≤ D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ D*m n)
variable (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)

variable {α δ : ℝ}
local notation "F" => fun n V (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) l η => totalInput V (wrappedWindow g n) (α*ε n^2) δ B η β l

include scale hd aspect hg

-- R23 (204). Expand the projection as a restriction on the normal
-- distance of the marked site. The other slots remain unrestricted.
example (hb : 0< B) (u : FixedProduct (ℓ*B)) (j d : ℕ) (η : ℝ) {r : ℝ} (hr : 0< r) :
    ∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,∀ h : Fin (layerPred j+3),
      let A := W n s
      let V := fun f => (slabV195 A B (η/n) (halfSlots f) j).val
      let e := fun x : ComplexSlots (SlabCoord (Site n (m n))) (layerPred j+3) =>
        layerSize (fun v => if endDepth (Sum.elim Prod.fst Prod.fst (v h))≤ d then x v else 0)
      e (V (faceHessian A (η/n)))< r ∧
      e (V (productInput A (wrappedWindow g n) B η u))< r := by
  filter_upwards [r23_204 p a scale hd aspect g hg hb u j d η hr] with n q
  obtain ⟨s,w⟩ := q
  refine ⟨s,fun h => ?_⟩
  have t := w h
  simpa only [show ∀ x : ComplexSlots (SlabCoord (Site n (m n))) (layerPred j+3),
    leg194 (band204 d) h x=(fun v => if endDepth (Sum.elim Prod.fst Prod.fst (v h))≤ d then x v else 0) from fun x => funext (band_entry204 d h x)] using t

example (ha : 0< α) (d : 0< δ) (hB : δ≤ B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) (j width : ℕ)
    (η : ℝ) {r : ℝ} (hr : 0< r) :
    ∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,∀ h : Fin (layerPred j+3),
      let A := W n s
      let x := (slabV195 A B (η/n) (halfSlots (F n A β l η)) j).val
      layerSize (fun v => if endDepth (Sum.elim Prod.fst Prod.fst (v h))≤ width then x v else 0)< r := by
  filter_upwards [r23_204_total p a scale hd aspect g hg ha d hB β l j width η hr] with n q
  obtain ⟨s,w⟩ := q
  refine ⟨s,fun h => ?_⟩
  have t := w h
  rw [funext (band_entry204 width h _)] at t
  exact t

end

section
open SlabHeat3D.EulerSum
open Finset Filter MeasureTheory Set PacketTopology Fin.CommRing
open scoped Matrix Matrix.Norms.L2Operator Topology SchwartzMap FourierTransform
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0< ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n< ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
variable {B : ℝ}
variable {D : ℝ} (hd : 0≤ D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ D*m n)
variable (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)

variable {α δ : ℝ}
local notation "F" => fun n V (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) l η => totalInput V (wrappedWindow g n) (α*ε n^2) δ B η β l


-- R23 (205), open to periodic. Keep both time endpoints and the adjoint.
include scale hd aspect hg in
example (ha : 0< α) (d : 0< δ) (hB : δ≤ B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) (j : ℕ)
    (η : ℝ) {r : ℝ} (hr : 0< r) :
    ∀ᶠ T : ℝ in atTop,∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,∀ h : Fin (layerPred j+3),
      let A := W n s
      let x := (slabV195 A B (η/n) (halfSlots (F n A β l η)) j).val
      let O := (6:ℝ) • kernel197 A 0 false-
        (6:ℝ) • (∫ t in Icc (0:ℝ) ((B+1)*n),kernel197 A t true*(propMatrix192 A t)ᵀ)
      let P := (6:ℝ) • (periodicKernel205 (n:=n) (M:=m n) ν 0 false)-
        (6:ℝ) • (∫ t in Icc (0:ℝ) T,periodicKernel205 ν t true*bareRotation ν t)
      layerSize (leg194 (O-P) h x)< r :=
  r23_205_periodic_total p a scale hd aspect g hg ha d hB β l j η hr

-- The finite Fourier coefficient has one volume denominator inside
-- each factor of the cube. The outer displacement sum has none.
include p in
example {n M : ℕ} [NeZero M] (T : ℝ) (v : SlabCoord (Site n M) → ℂ)
    (k : SlabGrid n M) (i : Bool) :
    let h := fun t : ℝ => ∑ z : Site n M,slabChar k (-z)*
      ((∑ q : SlabGrid n M,slabChar q z*
        ((Real.cos (t*bareFrequency ν (gridPoint 0 q)):ℂ)/
          (bareFrequency ν (gridPoint 0 q):ℂ)^2))/(slabVolume n M:ℂ))^3
    gridPair (complexStiffness (periodicCut205 ν T) *ᵥ v) k i=
      if i then -6*(∫ t in Icc (0:ℝ) T,h t*
        (∑ j,bareFlowSymbol ν t (gridPoint 0 k) true j*gridPair v k j))
      else 6*(bareFrequency ν (gridPoint 0 k):ℂ)⁻¹*(h 0*gridPair v k true) := by
  have e (t : ℝ) (q : SlabGrid n M) : link205 ν t (gridPoint 0 q)=
      (Real.cos (t*bareFrequency ν (gridPoint 0 q)):ℂ)/(bareFrequency ν (gridPoint 0 q):ℂ)^2 :=
    link_cos205 p t (gridPoint 0 q).2
  simpa only [gridCube205,bareGridLine,e] using grid_cut205 p T v k i

end

section
open SlabHeat3D.EulerSum
open Finset Filter MeasureTheory Set PacketTopology Fin.CommRing
open scoped Matrix Matrix.Norms.L2Operator Topology SchwartzMap FourierTransform
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0< ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n< ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
variable {B : ℝ}
variable {D : ℝ} (hd : 0≤ D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ D*m n)
variable (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)

variable {α δ : ℝ}
local notation "F" => fun n V (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) l η => totalInput V (wrappedWindow g n) (α*ε n^2) δ B η β l


-- R23 (205). The actual open board still runs to (B+1)n.
-- Its replacement has no remaining time cutoff.
include scale hd aspect hg in
example (ha : 0< α) (d : 0< δ) (hB : δ≤ B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) (j : ℕ)
    (η : ℝ) {r : ℝ} (hr : 0< r) :
    ∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,∀ h : Fin (layerPred j+3),
      let A := W n s
      let x := (slabV195 A B (η/n) (halfSlots (F n A β l η)) j).val
      let O := (6:ℝ) • kernel197 A 0 false-
        (6:ℝ) • (∫ t in Icc (0:ℝ) ((B+1)*n),kernel197 A t true*(propMatrix192 A t)ᵀ)
      layerSize (leg194 (O-sampled205 (infiniteSymbol205 ν)) h x)< r :=
  r23_205_total p a scale hd aspect g hg ha d hB β l j η hr

-- Check both rows on arbitrary data, with the original Haar signs,
-- the cube after integration, and the return integral to infinity.
open scoped ComplexConjugate in
include p in
example {n M : ℕ} [NeZero M] (v : SlabCoord (Site n M) → ℂ)
    (k : SlabGrid n M) (i : Bool) :
    let w := (gridPoint 0 k).2
    let h := fun t : ℝ => ∑' x : RelativeStep,conj (stepWave x w)*
      (∫ q,stepWave x q*((Real.cos (t*bareFrequency ν (0,q)):ℂ)/
        (bareFrequency ν (0,q):ℂ)^2) ∂waveLaw)^3
    gridPair (complexStiffness (infiniteBoard205 ν) *ᵥ v) k i=
      ∑ j,(if i then -6*(∫ t in Ioi (0:ℝ),h t*barePolarFlow ν t (0,w) true j)
        else if j then 6*(bareFrequency ν (0,w):ℂ)⁻¹*h 0 else 0)*gridPair v k j := by
  simpa only [infiniteSymbol205,Matrix.of_apply,returnWave205,h_formula205 p] using
    infinite_action205 p v k i

end

section
open SlabHeat3D.EulerSum
open Finset Filter MeasureTheory Set PacketTopology Fin.CommRing
open scoped Matrix Matrix.Norms.L2Operator Topology SchwartzMap FourierTransform
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0< ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n< ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
variable {B : ℝ}
variable {D : ℝ} (hd : 0≤ D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ D*m n)
variable (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)

variable {α δ : ℝ}
local notation "F" => fun n V (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) l η => totalInput V (wrappedWindow g n) (α*ε n^2) δ B η β l


-- Both diagonal readings, with the original signs and the half-line integral.
open scoped ComplexConjugate in
include p in
example (k : SlabWave) (s : Bool) :
    let w := (bareFrequency ν (0,k):ℂ)
    let σ := (waveSign s:ℂ)
    (∑ i,conj (energyPolar s i)*(∑ j,infiniteSymbol205 ν k i j*energyPolar s j))=
      -3*Complex.I*σ*h205 ν 0 k/w-
        3*(∫ t in Ioi (0:ℝ),h205 ν t k*Complex.exp (-Complex.I*σ*w*t)) :=
  diagonal_read206 p k s

-- The actual fixed layer entering (210), with all legs, the next descent
-- and the initial fourth-order term. Keep the signed frequency integral.
variable (hl : 0<ℓ)
include scale hd aspect hg hl in
example (ha : 0< α) (d : 0< δ) (hB : δ≤ B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (inv : MatchesTime ℓ B β)
    (l : List (FixedProduct (ℓ*B))) (j : ℕ) :
    Tendsto (fun n => ∫ η,if s : 3*ε n< ν^4 then
      let A := W n s
      let x := halfSlots (F n A β l η)
      let y := layerY A (growingWindows B n)
        (paperWeights (growingWindows B n) (fun _ => 1) (η/n)) x (j+1)
      let read := fun v : ComplexSlots (SlabCoord (Site n (m n))) (layerPred j+3) =>
        sourceRead ν 1 (ε n) (B*n) (η/n) (physicalGrade p zero_le_one (a n) A v)
      (ε n:ℂ)^(j+1)*((if j=0 then 6*read (action197 A 0 false y)
        else read (shiftMap199 (star194 A ν (ε n)) A y))-
        6*read (back199 p (a n) s B η x (j+1))-
        read (∑ h : Fin (layerPred j+3),leg194 (sampled205 (diagonal206 ν)) h y))
      else 0) atTop (𝓝 0) :=
  (retained_fades207 p a scale hd aspect g hg hl ha d hB β inv l j).2

end

section
open SlabHeat3D.EulerSum
open Finset Filter MeasureTheory Set PacketTopology Fin.CommRing
open scoped Matrix Matrix.Norms.L2Operator Topology SchwartzMap FourierTransform
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0< ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n< ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
variable {B : ℝ}
variable {D : ℝ} (hd : 0≤ D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ D*m n)
variable (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)

variable {α δ : ℝ}
local notation "F" => fun n V (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) l η => totalInput V (wrappedWindow g n) (α*ε n^2) δ B η β l


variable (hl : 0<ℓ)

-- At L₀=L+1 the original mean and the static term disappear together.
include scale hd aspect hg hl in
example (ha : 0< α) (d : 0< δ) (hB : δ≤ B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (inv : MatchesTime ℓ B β)
    (l : List (FixedProduct (ℓ*B))) {r : ℝ} (hr : 0< r) :
    ∀ᶠ i in atTop,∀ᶠ n in atTop,
      ‖∫ η,if s : 3*ε n< ν^4 then
        let A := W n s
        let x := halfSlots (F n A β l η)
        let R := growingWindows B n
        let w := paperWeights R (fun _ => 1) (η/n)
        let y := layerY A R w x (i+2)
        let u := layerMean A (R (i+1)) (η/n) (nextLayerX A R w x (i+1))
        let v := shiftMap199 (star194 A ν (ε n)) A y
        (ε n:ℂ)^i*sourceRead ν 1 (ε n) (B*n) (η/n) (physicalGrade p zero_le_one (a n) A u)+
          (ε n:ℂ)^(i+2)*sourceRead ν 1 (ε n) (B*n) (η/n) (physicalGrade p zero_le_one (a n) A v)
        else 0‖< r :=
  (top_small210 p a scale hd aspect g hg hl ha d hB β inv l hr).mono fun _ t =>
    t.mono fun _ z => z.2

-- R23 (210) with both ranges, the unmodified board evolution and source,
-- the sampled single-leg sum and the order of the two limits exposed.
include scale hd aspect hg hl in
example (ha : 0< α) (d : 0< δ) (hB : δ≤ B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (inv : MatchesTime ℓ B β)
    (l : List (FixedProduct (ℓ*B))) :
    Tendsto (fun L : ℕ => limsup (fun n : ℕ => ‖∫ η,
      source190 (m:=m) p a g α δ B β l n η-
      (if s : 3*ε n< ν^4 then
        let A := W n s
        let x := halfSlots (F n A β l η)
        let R := growingWindows B n
        let w := paperWeights R (fun _ => 1) (η/n)
        (∑ i ∈ range (L-1),(ε n:ℂ)^i*sourceRead ν 1 (ε n) (B*n) (η/n)
          (physicalGrade p zero_le_one (a n) A
            (layerMean A (R (i+1)) (η/n) (nextLayerX A R w x (i+1)))))+
        ∑ j ∈ range L,(ε n:ℂ)^(j+1)*sourceRead ν 1 (ε n) (B*n) (η/n)
          (physicalGrade p zero_le_one (a n) A
            (∑ h : Fin (layerPred j+3),leg194 (sampled205 (diagonal206 ν)) h (layerY A R w x (j+1))))
      else 0)‖) atTop) atTop (𝓝 0) :=
  (r23_210 p a scale hd aspect g hg hl ha d hB β inv l).2.2

end

section
open SlabHeat3D.EulerSum MeasureTheory Finset
open scoped Real ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

variable {ν : ℝ} (p : 0< ν)

-- The measure in (208) with the outer polarization, coefficient,
-- momentum constraint and regular coarea law exposed.
example (s : Bool) :
    waveLaw.withDensity (fun k => ENNReal.ofReal (-(d206 ν k s).re))=
      ((regularResonance ν p : Measure FreeWaves).withDensity (fun k =>
        ENNReal.ofReal (9*π/8 / (bareFrequency ν (0,k.2.1)^2*bareFrequency ν (0,k.2.2)^2*
          bareFrequency ν (0,k.1+k.2.1-k.2.2)^2)))).map Prod.fst := by
  simp_rw [loss_both208 p]
  exact marginal_measure208 p

-- Only the four diagonal products in q₃. Keep both signs and the full
-- frequency denominator before cancelling the selected leg.
example {f g : SlabWave → ℂ} (c : Continuous f) (d : Continuous g) (s : Bool) :
    (9*(π:ℂ)/16)*(∫ k,∑ i : Fin 4,
      let w := fun j => (bareFrequency ν (0,collisionWaves k j):ℂ)
      let a := (waveSign (collisionSigns i):ℂ)*w i/(∏ j,w j)
      (a*f (collisionWaves k i))*(a*g (collisionWaves k i))
      ∂(regularResonance ν p : Measure FreeWaves))=
      ∫ k,f k*(2*((-(d206 ν k s).re:ℝ):ℂ)*g k) ∂waveLaw := by
  simp_rw [loss_both208 p]
  exact diagonal_loss208 p c d

end

section
open SlabHeat3D.EulerSum MeasureTheory Finset
open scoped Real ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

variable {ν : ℝ} (p : 0< ν)

-- At every outer momentum the exchange resonance is regular in
-- an internal coordinate, with the other three legs constrained.
include p in
example (x : SlabWave) :
    ∃ b,collisionPhase ν (x,b,x)=0 ∧
      fderiv ℝ (collisionChart ν (x,b,x)) 0 (0,0,(1,0,0))≠0 :=
  exchange208 p x

-- Both polarizations attain the same strictly positive minimum of
-- the negative real part, uniformly in the outer momentum.
include p in
example : ∃ (x : SlabWave) (m : ℝ),0< m ∧
    ∀ s : Bool,-(d206 ν x s).re=m ∧ ∀ y,m≤-(d206 ν y s).re := by
  obtain ⟨x,t,h⟩ := minimum_loss208 p
  refine ⟨x,loss208 ν x,t,fun s => ⟨loss_both208 p x s,fun y => ?_⟩⟩
  rw [loss_both208 p]
  exact h y

end
section
open SlabHeat3D.EulerSum Filter Finset PacketTopology Matrix
open scoped Matrix.Norms.L2Operator Topology SchwartzMap FourierTransform
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0< ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n< ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
variable {B : ℝ}
variable {D : ℝ} (hd : 0≤ D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ D*m n)

-- Expose the same real coefficients on all boards, the negative
-- square, the two transverse averages and the final transposed spin.
include p in
example {δ : ℝ} (h : 0< δ) :
    ∃ P Q : RealPoly211,∀ (n M : ℕ) [NeZero M],
      let A := (bareSpin (n:=n) (M:=M) ν)ᵀ
      let E := fun T : RealPoly211 => T.eval (fun r => r • (1:Matrix
        (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ))
        (-(A*A)) (shift211 false) (shift211 true)
      ‖D206 ν-(E P+E Q*A)‖≤ δ :=
  periodic_approx211 p h

-- Both inputs of (111), both final weights and the actual pairing,
-- with the polynomial chosen before η and the board limit.
include scale hd aspect in
example (hb : 0< B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (u : FixedProduct (ℓ*B)) (j : ℕ) {δ : ℝ} (h : 0< δ) :
    ∃ P Q : RealPoly211,∀ η : ℝ,∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,
      ∀ f,f=faceHessian (W n s) (η/n) ∨
        f=productInput (W n s) (wrappedWindow g n) B η u →
      ∀ x,x=(slabV195 (W n s) B (η/n) (halfSlots f) j).val ∨
        x=((Real.sqrt n:ℂ)⁻¹)^(j+1) • layerIntegral (W n s) (growingWindows B n j)
          (portPhase (η/n)) (nextLayerX (W n s) (growingWindows B n)
            (paperWeights (growingWindows B n) (fun _ => 1) (η/n)) (halfSlots f) j) →
      let Y := ∑ i,leg194 (D206 ν) i x
      let Z := ∑ i,leg194 (board211 P Q (energyDriftMatrix (W n s))ᵀ) i x
      layerSize (Y-Z)< δ ∧
      ‖bracket196 p (a n) s B η Y-bracket196 p (a n) s B η Z‖< δ := by
  obtain ⟨P,Q,_,_,v⟩ := physical_approx211 p a scale hd aspect hb g hg u j h
  exact ⟨P,Q,v⟩

end
section
open SlabHeat3D.EulerSum Filter Finset PacketTopology Matrix
open MeasureTheory Set
open scoped Interval ContDiff Matrix.Norms.L2Operator Topology SchwartzMap FourierTransform
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0< ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n< ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
variable {B : ℝ}
variable {D : ℝ} (hd : 0≤ D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ D*m n)

-- Expose the time reversal, clock, volume and finite-board coefficient in (102).
include p in
example {n M : ℕ} [NeZero M] {e : ℝ} (he : 0≤ e) (hn : 0< n) (hb : 0≤ B)
    (η : ℝ) {f : Phase n M → ℂ} (hf : MemLp f 2 (gibbs n M ν 1 e))
    {g : ℝ → ℂ} (hg : Continuous g) :
    ‖sourceRead ν 1 e (B*n) (η/n) f -
      (∫ r in (0:ℝ)..B,g r*(((n:ℝ)/slabVolume n M) •
        (∫ x, (trueSource ν 1 e (n*(B-r)) x:ℂ)*f (momentumReverse x) ∂gibbs n M ν 1 e)))‖^2 ≤
      (∫ r in (0:ℝ)..B,‖portPhase η (B-r)-g r‖^2)*
        ((n:ℝ)/(n+1)*((∫ x,‖f x‖^2 ∂gibbs n M ν 1 e)/slabVolume n M)) :=
  source_clock_error211 p he hn hb η hf hg

-- One fixed smooth weight handles both final segments and both sums over legs.
include scale hd aspect in
example (hb : 0< B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (u : FixedProduct (ℓ*B)) (j : ℕ) {δ : ℝ} (h : 0< δ) :
    ∃ P Q : RealPoly211,
      (∀ (n M : ℕ) [NeZero M],‖D206 ν-board211 P Q
        ((bareSpin ν : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)ᵀ)‖≤ δ) ∧
      ∀ η : ℝ,∃ w : ℝ → ℂ,ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ tsupport w ⊆ Ioo 0 B ∧
      ∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,
        ∀ f,f=faceHessian (W n s) (η/n) ∨
          f=productInput (W n s) (wrappedWindow g n) B η u →
        ∀ x,x=(slabV195 (W n s) B (η/n) (halfSlots f) j).val ∨
          x=((Real.sqrt n:ℂ)⁻¹)^(j+1) • layerIntegral (W n s) (growingWindows B n j)
          (portPhase (η/n)) (nextLayerX (W n s) (growingWindows B n)
            (paperWeights (growingWindows B n) (fun _ => 1) (η/n)) (halfSlots f) j) →
        let Y := ∑ i,leg194 (D206 ν) i x
        let Z := ∑ i,leg194 (board211 P Q (energyDriftMatrix (W n s))ᵀ) i x
        let F := fun z => slabRead ν 1 (ε n) B (fun r =>
          complexObservable p zero_le_one (a n) (W n s) (d:=layerPred j+1) (w r • z))
        ‖bracket196 p (a n) s B η x-F x‖< δ ∧
        ‖bracket196 p (a n) s B η Y-F Z‖< δ :=
  physical_clock211 p a scale hd aspect hb g hg u j h

end
section
open SlabHeat3D.EulerSum MeasureTheory Set Filter
open scoped Interval Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

-- The corrected (212) divided by n. Both boundary values remain.
example {ν ε B : ℝ} (p : 0< ν) (a : 0≤ ε) (s : 3*ε< ν^4)
    {n M k : ℕ} [NeZero M] (hn : 0< n) (hb : 0≤ B)
    {x d : ℝ → ComplexSlots (SlabCoord (Site n M)) (k+2)} (h : Time213 B x d) :
    let Z := gradeMap213 (M:=M) (k:=k) p a s
    let P := unitRead (M:=M) p zero_le_one a hn B
    slabRead ν 1 ε B (fun r => generatorMap213 p a s (x r)) =
      (∫ r in (0:ℝ)..B,P r (Z (d r)))-(P B (Z (x B))-P 0 (Z (x 0))) :=
  parts213 p a s hn hb h

-- Expand the H¹ hypotheses and the sum over all legs in (213).
example {m : ℕ → ℕ} [∀ n,NeZero (m n)] {ν ℓ B R : ℝ} (p : 0< ν)
    {ε : ℕ → ℝ} (a : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ)) (hb : 0< B) {k : ℕ}
    (x d : ∀ n,3*ε n< ν^4 → ℝ → ComplexSlots (SlabCoord (Site n (m n))) (k+2))
    (h : ∀ᶠ n in atTop,∀ s,ContinuousOn (x n s) (Icc 0 B) ∧
      MemLp (d n s) 2 (volume.restrict (Ioc 0 B)) ∧
      (∀ u v,0≤ u → u≤ v → v≤ B → (∫ r in u..v,d n s r)=x n s v-x n s u) ∧
      (∫ t in (0:ℝ)..B,(cLength (x n s t)/Real.sqrt (slabVolume n (m n)))^2)≤ R ∧
      (∫ t in (0:ℝ)..B,(cLength (d n s t)/Real.sqrt (slabVolume n (m n)))^2)≤ R) :
    Tendsto (fun n => if s : 3*ε n< ν^4 then
      let U := hartreeEnergyRoot n (m n) p zero_le_one (a n) s
      slabRead ν 1 (ε n) B (fun t => complexObservable p zero_le_one (a n) U
        (fun v => ∑ i,driftLeg U i (x n s t) v)) else 0) atTop (𝓝 0) := by
  apply weak_drift213 p a scale hb x d
  filter_upwards [h] with n q s
  obtain ⟨c,v,t,b,e⟩ := q s
  exact ⟨⟨c,v,t⟩,b,e⟩

end
section
open SlabHeat3D.EulerSum MeasureTheory Set Filter Finset
open scoped Interval Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0< ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n< ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
local notation "J" => fun n => SlabCoord (Site n (m n))
variable {B : ℝ}
variable {k : ℕ}
variable {D : ℝ} (hd : 0≤ D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ D*m n)
local notation "Iₙ" => fun n => Site n (m n)
local notation "E" => fun n => (Iₙ n → ComplexSlots (J n) k)

-- Expand the marked legs and the volume-normalized tail energies.
include scale hd aspect in
example (hb : 0< B) {L δ : ℝ} (lp : 0≤ L) (hp : 0< δ) :
    ∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,0< n ∧
      ∀ (y : Iₙ n → Iₙ n) (c : Bool) (x d : ℝ → E n),Time213 B x d →
        (∫ t in (0:ℝ)..B,(∑ i,cMass (x t i))/slabVolume n (m n))≤ L →
        (∫ t in (0:ℝ)..B,(∑ i,cMass (d t i))/slabVolume n (m n))≤ L →
        ‖slabRead ν 1 (ε n) B (fun r => complexObservable p zero_le_one (a n) (W n s)
          (symSlots (∑ i,attachLeg (lagRow44 (W n s) false i) (attachLeg (lagRow44 (W n s) false i) (attachLeg (lagRow44 (W n s) c (y i)) (x r i))))))‖< δ := by
  filter_upwards [marked_small213 (m:=m) (k:=k) p a scale hd aspect hb lp hp] with n q
  obtain ⟨s,hn,u⟩ := q
  refine ⟨s,hn,fun y c x d h r v => u y c x d ⟨h,?_,?_⟩⟩
  · simpa only [tail_sq213] using r
  · simpa only [tail_sq213] using v

-- Both fresh reads and the original propagated third row after removing the spatial cutoffs.
include scale hd aspect in
example (hb : 0< B) {t : ℝ} (ht : 0≤ t) (b c : Bool)
    (x d : ∀ n,3*ε n< ν^4 → ℝ → E n) {L₀ : ℝ} (lp : 0≤ L₀)
    (h : ∀ᶠ n in atTop,∀ s,tails213 B L₀ (x n s) (d n s)) :
    Tendsto (fun n => if s : 3*ε n< ν^4 then
      let U := W n s
      slabRead ν 1 (ε n) B (fun r => complexObservable p zero_le_one (a n) U
        (symSlots (∑ j,∑ i,((freshMatrix192 U t b i j:ℂ)*freshMatrix192 U t c i j) •
          attachLeg (lagRow44 U false j) (attachLeg (lagRow44 U false j)
            (attachLeg (initialReading U t i) (x n s r i)))))) else 0) atTop (𝓝 0) :=
  contact_limit213 p a scale hd aspect hb ht b c x d lp h

end
section
open SlabHeat3D.EulerSum MeasureTheory Set Filter Finset
open scoped Matrix Matrix.Norms.L2Operator Topology Interval ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
variable {n M l : ℕ} [NeZero M] {ν ε : ℝ} (p : 0< ν) (a : 0≤ ε) (s : 3*ε< ν^4)
local notation "J" => SlabCoord (Site n M)
local notation "W" => hartreeEnergyRoot n M p zero_le_one a s
local notation "C" => (energyDriftMatrix W)ᵀ

-- The physical equation at every derivative order, with the full damping schedule.
example {B : ℝ} (P Q : RealPoly211) (K : ℕ) (x : ComplexSlots J (layerPred l+3))
    (g : ℝ → ℂ) (c : ContDiff ℝ ∞ g) (h : tsupport g ⊆ Ioo 0 B) (m : ℕ) :
    let H := start214 (l:=l) x
    let V := fun i => iteratedDeriv m (state214 W ε P Q K H g i)
    let A := C+ε^2 • board211 P Q C
    let d := fun i : ℕ => if i≤ K then (0:ℝ) else
      ((2*(l+i)+4:ℕ):ℝ)*Real.exp (2*(7/5:ℝ)^(i-K-1))
    (∀ i,V i 0=0) ∧
    (∀ r,HasDerivAt (V 0) ((n:ℝ) • slots203 (V 0 r) A + iteratedDeriv m g r • H) r) ∧
    ∀ i r,HasDerivAt (V (i+1))
      ((n:ℝ) • slots203 (V (i+1) r) A - d (i+1) • V (i+1) r +
        ((n:ℝ)*ε) • complexRaise W⁻¹ (V i r)) r := by
  dsimp only
  simp_rw [state_time214 _ _ _ _ _ _ c h]
  have t := c.continuous_iteratedDeriv m
    (show (m : WithTop ℕ∞)≤∞ from (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top m)).le)
  refine ⟨fun i => state_zero214 _ _ _ _ _ _ _ i,fun r => ?_,fun i r => rise214 _ _ _ _ _ _ t i r⟩
  simpa only [damping214,Nat.zero_le,if_true,zero_smul,sub_zero,drift214] using
    input214 W ε P Q K (start214 (l:=l) x) t r

-- Both exponential factors, all slots, and the retarded time in (216).
example (hn : 0< n) (P Q : RealPoly211) (K : ℕ) (H : SlotLevel n M l 0)
    (g : ℝ → ℂ) (i : ℕ) (r : ℝ) :
    state214 W ε P Q K H g (i+1) r=ε • ∫ t in (0:ℝ)..(n:ℝ)*r,
      Real.exp (-damping214 l K (i+1)*t/n) •
        (fun u => ∑ v,Complex.ofReal (∏ h, (propMatrix192 W t *
          NormedSpace.exp ((ε^2*t) • board211 P Q C)) (u h) (v h)) *
          complexRaise W⁻¹ (state214 W ε P Q K H g i (r-t/n)) v) :=
  physical_micro214 p a s hn P Q K H g i r

end
section
open SlabHeat3D.EulerSum MeasureTheory Set Filter Finset
open scoped Matrix Matrix.Norms.L2Operator Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

-- R24 §4. Both directions, with the rate chosen before the board polynomials.
example {ν : ℝ} (p : 0< ν) :
    ∃ r>0,∃ H : ℝ,∀ P Q : RealPoly211,∃ L : ℝ,
      ∀ (n M : ℕ) [NeZero M] {ε : ℝ} (a : 0≤ ε) (s : 3*ε< ν^4),
        let U := hartreeEnergyRoot n M p zero_le_one a s
        let F := board211 P Q (energyDriftMatrix U)ᵀ
        (∀ i,(∑ j,|U i j| * Real.exp (r*slabDistance i j))≤ H ∧
          (∑ j,|U⁻¹ j i| * Real.exp (r*slabDistance i j))≤ H) ∧
        ∀ v : ℝ,∀ i,
          (∑ j,|NormedSpace.exp (v • F) i j| * Real.exp (r*distance215 i j))≤ Real.exp (|v| * L) ∧
          (∑ j,|NormedSpace.exp (v • F) j i| * Real.exp (r*distance215 i j))≤ Real.exp (|v| * L) := by
  obtain ⟨r,rp,H,_,f⟩ := local_matrices215 p
  refine ⟨r,rp,H,fun P Q => ?_⟩
  obtain ⟨L,_,g⟩ := f P Q
  refine ⟨L,?_⟩
  intro n M _ ε a s U F
  obtain ⟨u,w,_,_,_,b⟩ := g n M a s
  exact ⟨fun i => ⟨u.2.1 i,w.2.2 i⟩,fun v i => ⟨(b v).2.1 i,(b v).2.2 i⟩⟩

-- R24 (216). Both marks, arbitrary remaining degree, same square-root volume on both sides.
example {ν : ℝ} (p : 0< ν) (P Q : RealPoly211) (B : ℝ) :
    ∃ R : ℝ,0≤ R ∧ ∃ w : RelativeStep → ℝ,(∀ u,0≤ w u) ∧ Summable w ∧
      ∀ (n M : ℕ) [NeZero M] {ε : ℝ} (a : 0≤ ε) (s : 3*ε< ν^4),
        let U := hartreeEnergyRoot n M p zero_le_one a s
        ∀ t : ℝ,0≤ t → ε^2*t≤ B →
          ∀ {k d : ℕ} (e : MarkLayout k d) (x : ComplexSlots (SlabCoord (Site n M)) k)
            (h D : ℝ),0≤ D →
            (∀ τ b,cLength (read193 τ U (t+h) e b x)/Real.sqrt (slabVolume n M)≤ D) →
            ∀ σ c,cLength (read193 σ U h e c
              (tensor214 (NormedSpace.exp (t • drift214 U ε P Q)) x))/Real.sqrt (slabVolume n M)
              ≤ R^d*((2*(∑' u,w u))^2*D) := by
  obtain ⟨R,r,w,g,m,b⟩ := physical215 p P Q B
  refine ⟨R,r,w,g,m,?_⟩
  intro n M _ ε a s U t ht bt k d e x h D dp q σ c
  exact ((b n M a s).2 t ht bt).2 e x h dp q σ c

end
section
open SlabHeat3D.EulerSum SlabHeat3D.PacketTopology MeasureTheory Set Filter Finset
open scoped Matrix Matrix.Norms.L2Operator Topology SchwartzMap FourierTransform
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

-- R24 §4, (167) after propagation on the three new position legs.
example {n M : ℕ} [NeZero M] {ν ε R B C : ℝ} (p : 0< ν) (a : 0≤ ε) (s : 3*ε< ν^4)
    (P Q : RealPoly211) (hr : 0< R) (hc : 0≤ C) (bp : 0≤ B) (scale : ε^2*R≤ B)
    {X : Type} [Fintype X] (b : X → Site n M → ℝ → ℂ)
    (h : ∀ v i,MemLp (b v i) 2 (volume.restrict (Icc (0:ℝ) R))) :
    let W := hartreeEnergyRoot n M p zero_le_one a s
    let F := board211 P Q (energyDriftMatrix W)ᵀ
    let d := fun t i => NormedSpace.exp (t • drift214 W ε P Q) *ᵥ energyPositionRow W⁻¹ i
    (∀ t ∈ Icc (0:ℝ) R,positionMaximum W W⁻¹ t≤ C*(1+t)^(-((7:ℝ)/6))) →
    cLength (fun y : X × SlabCoord (Site n M) × SlabCoord (Site n M) × SlabCoord (Site n M) =>
      ∫ t in Icc (0:ℝ) R,∑ i,((d t i y.2.1:ℂ)*d t i y.2.2.1*d t i y.2.2.2)*b y.1 i t)≤
      Real.exp (B*‖F‖)^3 * Real.sqrt (12*(C*(1/ν^2)^2)*
        (∫ t in Icc (0:ℝ) R,∑ v,∑ i,‖b v i t‖^2)) := by
  intro W F d decay
  exact (birth215 p a s P Q hr hc bp scale decay h).plain

-- The first bound of (215) with the original volume and every damping factor visible.
example {m : ℕ → ℕ} [∀ n,NeZero (m n)] {ν ℓ B D : ℝ} (p : 0< ν)
    {ε : ℕ → ℝ} (a : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hd : 0≤ D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ D*m n)
    (hb : 0< B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (u : FixedProduct (ℓ*B)) (l : ℕ) (P₀ Q₀ P Q : RealPoly211)
    (w : ℝ → ℂ) (cw : Continuous w) :
    ∃ c : ℝ,0≤ c ∧ ∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,
      let W := hartreeEnergyRoot n (m n) p zero_le_one (a n) s
      ∀ η : ℝ,∀ f,f=faceHessian W (η/n) ∨ f=productInput W (wrappedWindow g n) B η u →
      ∀ x,x=(slabV195 W B (η/n) (halfSlots f) l).val ∨ x=phaseV211 W B (η/n) (halfSlots f) l →
      ∀ y,y=x ∨ y=slots203 x (board211 P₀ Q₀ (energyDriftMatrix W)ᵀ) →
      ∀ K i : ℕ,∀ r ∈ Icc (0:ℝ) B,
        cLength (state214 W (ε n) P Q K (start214 (l:=l) y) w i r)/Real.sqrt (slabVolume n (m n))≤
          Real.exp (c*((i:ℝ)+1)^6)*
            ∏ j ∈ Finset.range i,(Real.sqrt (1+damping214 l K (j+1)))⁻¹ := by
  obtain ⟨c,cp,t⟩ := first215 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw
  refine ⟨c,cp,?_⟩
  filter_upwards [t] with n h
  obtain ⟨s,v⟩ := h
  refine ⟨s,?_⟩
  intro W η f hf x hx y hy K i r hr
  rw [←product_eq215]
  exact v η f hf x hx y hy K i r hr

end
section
open SlabHeat3D.EulerSum SlabHeat3D.PacketTopology MeasureTheory Set Filter Finset
open scoped Matrix Matrix.Norms.L2Operator Topology SchwartzMap FourierTransform
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open Matrix
open scoped Matrix
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "G" => Matrix J J ℝ
local notation "Mat" => Matrix I I ℝ
variable {k d : ℕ}
local notation "Sh" => Fin 2 → Equiv.Perm I
local notation "X" => ComplexSlots J k
local notation "Y" => (Fin d → J) × I
local notation "Row" => I → J → ℝ
local notation "V" => slabVolume n M
local notation "C₂" => Fin 2 → Bool
variable {R : ℝ}
local notation "μ" => volume.restrict (Icc (0:ℝ) R)
variable {ν ε : ℝ} (p : 0< ν) (a : 0≤ ε) (s : 3*ε< ν^4)
local notation "W" => hartreeEnergyRoot n M p zero_le_one a s
variable (P Q : RealPoly211)
local notation "F" => board211 P Q (energyDriftMatrix W)ᵀ
local notation "A" => drift214 W ε P Q
local notation "U" => fun t : ℝ => NormedSpace.exp (t • A)
local notation "O" => fun t : ℝ => NormedSpace.exp ((ε^2*t) • F)
local notation "T" => ComplexSlots J (k+1)
local notation "L" => ComplexSlots J (k+3)
variable {l : ℕ} (K : ℕ) (H : SlotLevel n M l 0) {g : ℝ → ℂ}
local notation "Z₀" => state214 W ε P Q K H g
local notation "N" => (n:ℝ)

local notation "E" => Real.exp

-- (216) when both marks are old. Keep the variable bound inside the time square.
example {h B C Z : ℝ} (hr : 0< R) (hc : 0≤ C) (bp : 0≤ B)
    (zp : 0≤ Z) (scale : ε^2*R≤ B)
    (decay : ∀ t ∈ Icc (0:ℝ) R,positionMaximum W W⁻¹ t≤ C*(1+t)^(-((7:ℝ)/6)))
    (outer : ∀ t ∈ Icc (0:ℝ) R,outer215 W (U t) h (t+h) Z)
    (σ : Sh) (c : C₂) (e : MarkLayout k d)
    {w : ℝ → ℝ} (cw : Continuous w) {x : ℝ → T} (cx : Continuous x)
    {H : ℝ → ℝ} (hp : ∀ t ∈ Icc (0:ℝ) R,0≤ H t)
    (hi : Integrable (fun t => (w t*H t)^2) μ)
    (q : ∀ t ∈ Icc (0:ℝ) R,∀ τ b,size193 τ W (t+h) (skipMark e) b (x t)≤ H t) :
    size193 σ W h (skipMark (skipMark (skipMark e))) c
      (∫ t,w t • tensor214 (U t) (rawRise W⁻¹ (x t)) ∂μ)≤
        Real.exp (B*‖F‖)^(d+3)*Z*threeCost ν C*Real.sqrt (∫ t,(w t*H t)^2 ∂μ) := by
  exact old_time215 p a s P Q hr hc bp zp scale decay outer σ c e cw cx hp hi q

-- (215) on a board with explicit input hypotheses. Check every layout and delay.
example (hn : 0< n) {B b C Z L₀ D D₀ G₀ c : ℝ}
    (scale : N*ε^2≤ b) (hc : 0< C) (zp : 0≤ Z) (dp : 0≤ D) (op : ‖F‖≤ L₀)
    (decay : ∀ t ∈ Icc (0:ℝ) (B*n),positionMaximum W W⁻¹ t≤ C*(1+t)^(-((7:ℝ)/6)))
    (outer : ∀ t ∈ Icc (0:ℝ) (B*n),∀ h,outer215 W (O t) h h Z ∧ outer215 W (U t) h (t+h) Z)
    (cg : Continuous g) (bound : ∀ r ∈ Icc (0:ℝ) B,‖g r‖≤ G₀)
    (size : layerSize H≤ D₀)
    (seed : ∀ h : ℝ,0≤ h → h≤ B*n → reads215 W h H (D*delay193 h))
    (base : max (B*(E (b*B*L₀)^(2*l+4)*(G₀*D₀)))
      (B*(E (b*B*L₀)^(2*l+4)*(Z*(G₀*D))))≤ E c)
    (step : ∀ i : ℕ,stepCost215 l i (b*B*L₀)
      (max (threeCost ν C*Real.sqrt (b*(B+1))) (markCost215 ν C B b Z))*
      E (c*((i:ℝ)+1)^6)≤ E (c*((i+1:ℕ)+1:ℝ)^6)) :
    ∀ i : ℕ,∀ r ∈ Icc (0:ℝ) B,∀ h : ℝ,0≤ h → h≤(B-r)*n →
      ∀ j : ℕ,∀ e : MarkLayout (2*(l+i)+4) j,∀ σ : Sh,∀ u : C₂,
        Real.sqrt n * size193 σ W h e u (Z₀ i r) ≤
          E (c*((i:ℝ)+1)^6)*(product215 l K i/q215 l K i)*(1+h)^(-((1:ℝ)/13)) := by
  intro i r hr h hp win j e σ u
  exact tower_marks215 p a s P Q K H hn scale hc zp dp op decay outer cg bound size seed base step
    i r hr h hp win e σ u

end
section
open SlabHeat3D.EulerSum SlabHeat3D.PacketTopology MeasureTheory Set Filter Finset
open scoped Matrix Matrix.Norms.L2Operator Topology SchwartzMap FourierTransform
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

-- (215) with the physical offset restriction, the entire product and the current divisor.
example {m : ℕ → ℕ} [∀ n,NeZero (m n)] {ν ℓ B D : ℝ} (p : 0< ν)
    {ε : ℕ → ℝ} (a : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hd : 0≤ D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ D*m n)
    (hb : 0< B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (u : FixedProduct (ℓ*B)) (l : ℕ) (P₀ Q₀ P Q : RealPoly211)
    (w : ℝ → ℂ) (cw : Continuous w) :
    ∃ c : ℝ,0≤ c ∧ ∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,
      let W := hartreeEnergyRoot n (m n) p zero_le_one (a n) s
      ∀ η : ℝ,∀ f,f=faceHessian W (η/n) ∨ f=productInput W (wrappedWindow g n) B η u →
      ∀ x,x=(slabV195 W B (η/n) (halfSlots f) l).val ∨ x=phaseV211 W B (η/n) (halfSlots f) l →
      ∀ y,y=x ∨ y=slots203 x (board211 P₀ Q₀ (energyDriftMatrix W)ᵀ) →
      ∀ K i : ℕ,∀ r ∈ Icc (0:ℝ) B,∀ h : ℝ,0≤ h → h≤(B-r)*n →
      ∀ d : ℕ,∀ e : MarkLayout (2*(l+i)+4) d,∀ v : RelativeStep,∀ b : Fin 2 → Bool,
        Real.sqrt n*(cLength (offset193 v W h e b
          (state214 W (ε n) P Q K (start214 (l:=l) y) w i r))/Real.sqrt (slabVolume n (m n)))≤
          Real.exp (c*((i:ℝ)+1)^6)*
            ((∏ j ∈ Finset.range i,(Real.sqrt (1+damping214 l K (j+1)))⁻¹)/
              (Real.sqrt (1+damping214 l K i))⁻¹)*(1+h)^(-((1:ℝ)/13)) := by
  obtain ⟨c,cp,_,_,t⟩ := physical217 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw
  refine ⟨c,cp,?_⟩
  filter_upwards [t] with n q
  obtain ⟨s,f⟩ := q
  refine ⟨s,?_⟩
  intro W η x hx y hy z hz K i r hr h hp win d e v b
  rw [←product_eq215]
  exact (mul_le_mul_of_nonneg_left (offset193_le v W h e b _) (Real.sqrt_nonneg n)).trans
    (((f η x hx y hy z hz K r hr h hp win).2 i).2 e (rows193 n (m n) v) b)

-- (217) with the tolerance chosen before all the physical input and reading parameters.
example {m : ℕ → ℕ} [∀ n,NeZero (m n)] {ν ℓ B D : ℝ} (p : 0< ν)
    {ε : ℕ → ℝ} (a : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hd : 0≤ D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ D*m n)
    (hb : 0< B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (u : FixedProduct (ℓ*B)) (l : ℕ) (P₀ Q₀ P Q : RealPoly211)
    (w : ℝ → ℂ) (cw : Continuous w) :
    ∀ δ : ℝ,0< δ → ∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,
      let W := hartreeEnergyRoot n (m n) p zero_le_one (a n) s
      ∀ η : ℝ,∀ f,f=faceHessian W (η/n) ∨ f=productInput W (wrappedWindow g n) B η u →
      ∀ x,x=(slabV195 W B (η/n) (halfSlots f) l).val ∨ x=phaseV211 W B (η/n) (halfSlots f) l →
      ∀ y,y=x ∨ y=slots203 x (board211 P₀ Q₀ (energyDriftMatrix W)ᵀ) →
      ∀ K : ℕ,∀ r ∈ Icc (0:ℝ) B,∀ h : ℝ,0≤ h → h≤(B-r)*n →
      ∀ d : ℕ,∀ e : MarkLayout (2*(l+0)+4) d,∀ σ : Fin 2 → Equiv.Perm (Site n (m n)),
      ∀ b : Fin 2 → Bool,Real.sqrt n*size193 σ W h e b
        (state214 W (ε n) P Q K (start214 (l:=l) y) w 0 r)< δ := by
  obtain ⟨_,_,err,zero,t⟩ := physical217 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw
  intro δ hp
  filter_upwards [t,zero.eventually (gt_mem_nhds hp)] with n q small
  obtain ⟨s,f⟩ := q
  refine ⟨s,?_⟩
  intro W η x hx y hy z hz K r hr h ht win d e σ b
  exact ((f η x hx y hy z hz K r hr h ht win).1 e σ b).trans_lt small

end
section
open SlabHeat3D.EulerSum SlabHeat3D.PacketTopology MeasureTheory Set Filter Finset
open scoped Matrix Matrix.Norms.L2Operator Topology SchwartzMap FourierTransform
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped ContDiff

-- (218) on the symmetric physical input, using the same positive leadingReturn
-- as (195) and the actual derivative of its output in the factorial norm.
example {m : ℕ → ℕ} [∀ n,NeZero (m n)] {ν ℓ B D : ℝ} (p : 0< ν)
    {ε : ℕ → ℝ} (a : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hd : 0≤ D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ D*m n)
    (hb : 0< B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (u : FixedProduct (ℓ*B)) (l : ℕ) (P₀ Q₀ P Q : RealPoly211)
    (w : ℝ → ℂ) (cw : ContDiff ℝ ∞ w) (sw : tsupport w ⊆ Ioo 0 B) (lp : 0<ℓ) :
    ∀ δ : ℝ,0< δ → ∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,
      let W := hartreeEnergyRoot n (m n) p zero_le_one (a n) s
      ∀ η : ℝ,∀ f,f=faceHessian W (η/n) ∨ f=productInput W (wrappedWindow g n) B η u →
      ∀ x,x=(slabV195 W B (η/n) (halfSlots f) l).val ∨ x=phaseV211 W B (η/n) (halfSlots f) l →
      ∀ y,y=x ∨ y=slots203 x (board211 P₀ Q₀ (energyDriftMatrix W)ᵀ) →
      ∀ K : ℕ,∃ Z : ℝ → symmetricTensors (SlabCoord (Site n (m n))) (2*l+1+3),
        (∀ r,(Z r).val=state214 W (ε n) P Q K (start214 (l:=l) y) w 0 r) ∧
        let Y := fun r => (leadingReturn W⁻¹ (Z r)).val
        Real.sqrt ((((2*l+2:ℕ).factorial):ℝ)*(∫ r in Icc (0:ℝ) B,
          (cLength (Y r)/Real.sqrt (slabVolume n (m n)))^2+
          (cLength (deriv Y r)/Real.sqrt (slabVolume n (m n)))^2))≤ δ*ε n := by
  intro δ dp
  filter_upwards [first218 p a scale hd aspect lp hb g hg u l P₀ Q₀ P Q w cw sw δ dp] with n q
  obtain ⟨s,q⟩ := q
  refine ⟨s,?_⟩
  intro W η f hf x hx y hy K
  have sym := seed_sym214 W B (η/n) (halfSlots f) P₀ Q₀ hx hy
  let Z := fun r => (⟨state214 W (ε n) P Q K (start214 (l:=l) y) w 0 r,
    state_sym214 W (ε n) P Q K _ w cw.continuous sym 0 r⟩ :
    symmetricTensors (SlabCoord (Site n (m n))) (2*l+1+3))
  refine ⟨Z,fun _ => rfl,?_⟩
  change gradeH1218 B (fun r => (leadingReturn W⁻¹ (Z r)).val)≤_
  simp only [←down_eq218]
  exact q η f hf x hx y hy K

-- (219) in the original all-leg harmonic action with both the integral and pointwise bounds.
example {m : ℕ → ℕ} [∀ n,NeZero (m n)] {ν ℓ B D : ℝ} (p : 0< ν)
    {ε : ℕ → ℝ} (a : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hd : 0≤ D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ D*m n)
    (hb : 0< B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (u : FixedProduct (ℓ*B)) (l : ℕ) (P₀ Q₀ P Q : RealPoly211)
    (w : ℝ → ℂ) (cw : ContDiff ℝ ∞ w) (sw : tsupport w ⊆ Ioo 0 B) (K i : ℕ) :
    ∃ C : ℝ,0≤ C ∧ ∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,
      let W := hartreeEnergyRoot n (m n) p zero_le_one (a n) s
      ∀ η : ℝ,∀ f,f=faceHessian W (η/n) ∨ f=productInput W (wrappedWindow g n) B η u →
      ∀ x,x=(slabV195 W B (η/n) (halfSlots f) l).val ∨ x=phaseV211 W B (η/n) (halfSlots f) l →
      ∀ y,y=x ∨ y=slots203 x (board211 P₀ Q₀ (energyDriftMatrix W)ᵀ) →
      let X := fun r => harmonicAction W (state214 W (ε n) P Q K (start214 (l:=l) y) w i r)
      Real.sqrt ((((2*(l+i)+4:ℕ).factorial):ℝ)*(∫ r in Icc (0:ℝ) B,
        (cLength (X r)/Real.sqrt (slabVolume n (m n)))^2+
        (cLength (deriv X r)/Real.sqrt (slabVolume n (m n)))^2))≤ C/Real.sqrt n ∧
      ∀ r ∈ Icc (0:ℝ) B,layerSize (X r)≤ C/Real.sqrt n ∧ layerSize (deriv X r)≤ C/Real.sqrt n :=
  physical219 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw sw K i

end
section
open SlabHeat3D.EulerSum SlabHeat3D.PacketTopology MeasureTheory Set Filter Finset
open scoped Matrix Matrix.Norms.L2Operator Topology SchwartzMap FourierTransform
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped ContDiff

-- Restore the signed incoming degree and ε after the ordered integral.
example {n M l : ℕ} [NeZero M] (U : Matrix (Site n M) (Site n M) ℝ)
    (ε : ℝ) (P Q : RealPoly211) (K : ℕ) (H : SlotLevel n M l 0)
    (g : ℝ → ℂ) (hn : 0< n) (cg : Continuous g) (i : ℕ) {r : ℝ} (hr : 0≤ r) :
    state214 U ε P Q K H g (i+1) r=
      ε • ((-((2*(l+i)+4:ℕ):ℂ)) • symSlots
        (∫ t in Icc (0:ℝ) ((n:ℝ)*r),Real.exp (-damping214 l K (i+1)*t/n) •
          tensor214 (NormedSpace.exp (t • drift214 U ε P Q))
            (rawRise U⁻¹ (symSlots (state214 U ε P Q K H g i (r-t/n)))))) := by
  rw [piece_state218 U ε P Q K H g hn cg i hr,piece_integral218 U ε P Q K H g hn i hr]
  rw [show ((-(((2*(l+i)+3:ℕ):ℝ)+1):ℝ):ℂ) = -((2*(l+i)+4:ℕ):ℂ) by push_cast; ring]

-- The same size threshold controls both actual readings, uniformly in the shifts.
example {m : ℕ → ℕ} [∀ n,NeZero (m n)] {ν ℓ B D : ℝ} (p : 0< ν)
    {ε : ℕ → ℝ} (a : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hd : 0≤ D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ D*m n)
    (hb : 0< B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (u : FixedProduct (ℓ*B)) (l : ℕ) (P₀ Q₀ P Q : RealPoly211)
    (w : ℝ → ℂ) (cw : ContDiff ℝ ∞ w) (sw : tsupport w ⊆ Ioo 0 B) :
    ∀ K i : ℕ,∀ δ : ℝ,0< δ → ∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,
      let W := hartreeEnergyRoot n (m n) p zero_le_one (a n) s
      ∀ η : ℝ,
      ∀ f,f=faceHessian W (η/n) ∨
        f=productInput W (wrappedWindow g n) B η u →
      ∀ x,x=(slabV195 W B (η/n) (halfSlots f) l).val ∨
        x=phaseV211 W B (η/n) (halfSlots f) l →
      ∀ y,y=x ∨ y=slots203 x (board211 P₀ Q₀ (energyDriftMatrix W)ᵀ) →
      ∀ r ∈ Icc (0:ℝ) B,∀ e : MarkLayout (2*(l+i)+3+3) (2*(l+i)+3+1),
      (∃ j : Fin 2,3≤(e (.inl j)).val) → ∀ σ c,
        let Y := piece218 W (ε n) P Q K (start214 (l:=l) y) w i
        size193 σ W 0 e c (Y r)≤ δ ∧ size193 σ W 0 e c (deriv Y r)≤ δ :=
  old_time_physical218 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw sw

end
section
open SlabHeat3D.EulerSum SlabHeat3D.PacketTopology MeasureTheory Set Filter Finset
open scoped Matrix Matrix.Norms.L2Operator Topology SchwartzMap FourierTransform
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped ContDiff

-- R24 (218), after discarding the old triples. Check the sign, coefficient,
-- moving upper limit, full matrix, incoming level and output factorial norm.
example {m : ℕ → ℕ} [∀ n,NeZero (m n)] {ν ℓ B D : ℝ} (p : 0< ν)
    {ε : ℕ → ℝ} (a : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hd : 0≤ D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ D*m n)
    (hb : 0< B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (u : FixedProduct (ℓ*B)) (l : ℕ) (P₀ Q₀ P Q : RealPoly211)
    (w : ℝ → ℂ) (cw : ContDiff ℝ ∞ w) (sw : tsupport w ⊆ Ioo 0 B) :
    ∀ K i : ℕ,∀ δ : ℝ,0< δ → ∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,
      let W := hartreeEnergyRoot n (m n) p zero_le_one (a n) s
      ∀ η : ℝ,
      ∀ f,f=faceHessian W (η/n) ∨
        f=productInput W (wrappedWindow g n) B η u →
      ∀ x,x=(slabV195 W B (η/n) (halfSlots f) l).val ∨
        x=phaseV211 W B (η/n) (halfSlots f) l →
      ∀ y,y=x ∨ y=slots203 x (board211 P₀ Q₀ (energyDriftMatrix W)ᵀ) →
      let H := start214 (l:=l) y
      let Z := state214 W (ε n) P Q K H w
      let X := fun r => down218 W (2*(l+i)+3) (Z (i+1) r)+(6*ε n) •
        (∫ t in Icc (0:ℝ) ((n:ℝ)*r),Real.exp (-damping214 l K (i+1)*t/n) •
          newAction218 W (NormedSpace.exp (t • drift214 W (ε n) P Q)) (Z i (r-t/n)))
      Real.sqrt ((((2*(l+i)+4:ℕ).factorial):ℝ)*(∫ r in Icc (0:ℝ) B,
        (cLength (X r)/Real.sqrt (slabVolume n (m n)))^2+
        (cLength (deriv X r)/Real.sqrt (slabVolume n (m n)))^2))≤ δ*ε n :=
  triple_physical218 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw sw

-- The cutoff precedes the board limit. Check both frozen inputs, with
-- the actual derivative on the full integral and on the incoming curve.
example {m : ℕ → ℕ} [∀ n,NeZero (m n)] {ν ℓ B D : ℝ} (p : 0< ν)
    {ε : ℕ → ℝ} (a : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hd : 0≤ D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ D*m n)
    (hb : 0< B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (u : FixedProduct (ℓ*B)) (l : ℕ) (P₀ Q₀ P Q : RealPoly211)
    (w : ℝ → ℂ) (cw : ContDiff ℝ ∞ w) (sw : tsupport w ⊆ Ioo 0 B) (K i : ℕ) :
    ∀ δ : ℝ,0< δ → ∀ᶠ T : ℝ in atTop,∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,
      let W := hartreeEnergyRoot n (m n) p zero_le_one (a n) s
      ∀ η : ℝ,
      ∀ f,f=faceHessian W (η/n) ∨
        f=productInput W (wrappedWindow g n) B η u →
      ∀ x,x=(slabV195 W B (η/n) (halfSlots f) l).val ∨
        x=phaseV211 W B (η/n) (halfSlots f) l →
      ∀ y,y=x ∨ y=slots203 x (board211 P₀ Q₀ (energyDriftMatrix W)ᵀ) →
      let H := start214 (l:=l) y
      let Z := state214 W (ε n) P Q K H w i
      let R := newIntegral218 W (ε n) P Q K H w i
      ∀ r ∈ Icc (0:ℝ) B,
        layerSize (R r-(∫ t in Icc (0:ℝ) T,
          newAction218 W (NormedSpace.exp (t • drift214 W (ε n) P Q)) (Z r)))≤ δ ∧
        layerSize (deriv R r-(∫ t in Icc (0:ℝ) T,
          newAction218 W (NormedSpace.exp (t • drift214 W (ε n) P Q)) (deriv Z r)))≤ δ :=
  freeze_physical218 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw sw K i

end
section
open SlabHeat3D.EulerSum SlabHeat3D.PacketTopology MeasureTheory Set Filter Finset
open scoped Matrix Matrix.Norms.L2Operator Topology SchwartzMap FourierTransform
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped ContDiff

-- R24 (218), second line, with the positive descent from (195) on the
-- actual symmetric next level. Expand the cutoff, transpose, factor six,
-- incoming degree factorial, volume normalization and actual derivative.
example {m : ℕ → ℕ} [∀ n,NeZero (m n)] {ν ℓ B D : ℝ} (p : 0< ν)
    {ε : ℕ → ℝ} (a : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hd : 0≤ D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ D*m n)
    (hb : 0< B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (u : FixedProduct (ℓ*B)) (l : ℕ) (P₀ Q₀ P Q : RealPoly211)
    (w : ℝ → ℂ) (cw : ContDiff ℝ ∞ w) (sw : tsupport w ⊆ Ioo 0 B) :
    ∀ K i : ℕ,∀ δ : ℝ,0< δ → ∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,
      let W := hartreeEnergyRoot n (m n) p zero_le_one (a n) s
      ∀ η : ℝ,
      ∀ f,f=faceHessian W (η/n) ∨
        f=productInput W (wrappedWindow g n) B η u →
      ∀ x,x=(slabV195 W B (η/n) (halfSlots f) l).val ∨
        x=phaseV211 W B (η/n) (halfSlots f) l →
      ∀ y,y=x ∨ y=slots203 x (board211 P₀ Q₀ (energyDriftMatrix W)ᵀ) →
      let H := start214 (l:=l) y
      let Z := state214 W (ε n) P Q K H w
      ∃ Y : ℝ → symmetricTensors (SlabCoord (Site n (m n))) (2*(l+i)+3+3),
        (∀ r,(Y r).val=Z (i+1) r) ∧
        let R := (6:ℝ) • (∫ t in Icc (0:ℝ) ((2*B+1)*n),
          kernel197 W t true*(propMatrix192 W t)ᵀ)
        let X := fun r => (leadingReturn W⁻¹ (Y r)).val+ε n • slots203 (Z i r) R
        Real.sqrt ((((2*(l+i)+4:ℕ).factorial):ℝ)*(∫ r in Icc (0:ℝ) B,
          (cLength (X r)/Real.sqrt (slabVolume n (m n)))^2+
          (cLength (deriv X r)/Real.sqrt (slabVolume n (m n)))^2))≤ δ*ε n := by
  intro K i δ dp
  filter_upwards [second218 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw sw K i δ dp] with n q
  obtain ⟨s,q⟩ := q
  refine ⟨s,?_⟩
  intro W η f hf x hx y hy H Z
  have sym := seed_sym214 W B (η/n) (halfSlots f) P₀ Q₀ hx hy
  let Y := fun r => (⟨Z (i+1) r,state_sym214 W (ε n) P Q K H w cw.continuous sym (i+1) r⟩ :
    symmetricTensors (SlabCoord (Site n (m n))) (2*(l+i)+3+3))
  refine ⟨Y,fun _ => rfl,?_⟩
  change gradeH1218 B (fun r => (leadingReturn W⁻¹ (Y r)).val+
    ε n • slots203 (Z i r) (ret218 W B))≤_
  simp only [←down_eq218]
  exact q η f hf x hx y hy

-- Uniform open-board operator norm just before (218).
example {m : ℕ → ℕ} [∀ n,NeZero (m n)] {ν ℓ B D : ℝ} (p : 0< ν)
    {ε : ℕ → ℝ} (a : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hd : 0≤ D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ D*m n)
    (hb : 0< B) :
    ∃ C : ℝ,0≤ C ∧ ∀ᶠ n in atTop,∀ s : 3*ε n< ν^4,
      let W := hartreeEnergyRoot n (m n) p zero_le_one (a n) s
      ‖(6:ℝ) • (∫ t in Icc (0:ℝ) ((2*B+1)*n),
        kernel197 W t true*(propMatrix192 W t)ᵀ)‖≤ C :=
  return_norm218 p a scale hd aspect hb

end
section
open SlabHeat3D.EulerSum SlabHeat3D.PacketTopology MeasureTheory Set Filter Finset
open scoped Matrix Matrix.Norms.L2Operator Topology SchwartzMap FourierTransform
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped ContDiff

open Classical

-- R24 (218) at zero, in the actual clock and with the full selected drift.
example {m : ℕ → ℕ} [∀ n,NeZero (m n)] {ν ℓ B D : ℝ} (p : 0< ν)
    {ε : ℕ → ℝ} (a : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hd : 0≤ D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ D*m n)
    (hb : 0< B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (u : FixedProduct (ℓ*B)) (l : ℕ) (P₀ Q₀ P Q : RealPoly211)
    (w : ℝ → ℂ) (cw : ContDiff ℝ ∞ w) (sw : tsupport w ⊆ Ioo 0 B) :
    ∀ δ : ℝ,0< δ → ∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,
      let W := hartreeEnergyRoot n (m n) p zero_le_one (a n) s
      ∀ η : ℝ,
      ∀ f,f=faceHessian W (η/n) ∨
        f=productInput W (wrappedWindow g n) B η u →
      ∀ x,x=(slabV195 W B (η/n) (halfSlots f) l).val ∨
        x=phaseV211 W B (η/n) (halfSlots f) l →
      ∀ y,y=x ∨ y=slots203 x (board211 P₀ Q₀ (energyDriftMatrix W)ᵀ) →
      ∀ K : ℕ,
      let Z := state214 W (ε n) P Q K (start214 (l:=l) y) w
      ‖((n:ℝ)*ε n) • slabRead ν 1 (ε n) B (fun r =>
        complexObservable p zero_le_one (a n) W
          (symSlots ((3:ℂ) • selectedDrift W W⁻¹ (Z 0 r))))‖≤ δ := by
  have q := third_zero218 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw sw
  simp only [read_eq218,Function.comp_apply,same_eq218] at q
  exact q

-- Positive layers. Expand the surviving permutation sum, sign, factorial,
-- raising multiplicity and both powers of the coupling in the original clock.
example {m : ℕ → ℕ} [∀ n,NeZero (m n)] {ν ℓ B D : ℝ} (p : 0< ν)
    {ε : ℕ → ℝ} (a : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hd : 0≤ D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ D*m n)
    (hb : 0< B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (u : FixedProduct (ℓ*B)) (l : ℕ) (P₀ Q₀ P Q : RealPoly211)
    (w : ℝ → ℂ) (cw : ContDiff ℝ ∞ w) (sw : tsupport w ⊆ Ioo 0 B) :
    ∀ K i : ℕ,∀ δ : ℝ,0< δ → ∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,
      let W := hartreeEnergyRoot n (m n) p zero_le_one (a n) s
      ∀ η : ℝ,
      ∀ f,f=faceHessian W (η/n) ∨
        f=productInput W (wrappedWindow g n) B η u →
      ∀ x,x=(slabV195 W B (η/n) (halfSlots f) l).val ∨
        x=phaseV211 W B (η/n) (halfSlots f) l →
      ∀ y,y=x ∨ y=slots203 x (board211 P₀ Q₀ (energyDriftMatrix W)ᵀ) →
      let H := start214 (l:=l) y
      let Z := state214 W (ε n) P Q K H w
      let Y := piece218 W (ε n) P Q K H w i
      let k := 2*(l+i)+3
      ‖((n:ℝ)*ε n) • slabRead ν 1 (ε n) B (fun r =>
        complexObservable p zero_le_one (a n) W
          (symSlots ((3:ℂ) • selectedDrift W W⁻¹ (Z (i+1) r))))+
        ((n:ℝ)*ε n^2) • slabRead ν 1 (ε n) B (fun r =>
          complexObservable p zero_le_one (a n) W (symSlots
            (((3:ℂ)*(((k:ℂ)+1)*((((k+3).factorial:ℝ)⁻¹:ℝ):ℂ))) •
              ∑ e : LegPair (k+3),∑ σ ∈ univ.filter (fun σ => latest196 σ e),
                markMap196 W e (permMap196 σ (Y r)))))‖≤ δ := by
  have q := third_old218 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw sw
  simp only [read_eq218,Function.comp_apply,same_eq218,part_apply218,pairFactor218,permWeight197] at q
  exact q

end
section
open SlabHeat3D.EulerSum SlabHeat3D.PacketTopology MeasureTheory Set Filter Finset
open scoped Matrix Matrix.Norms.L2Operator Topology SchwartzMap FourierTransform
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped ContDiff

open Classical

-- R24 (218), third line for all fixed layers in the actual Gibbs clock.
example {m : ℕ → ℕ} [∀ n,NeZero (m n)] {ν ℓ B D : ℝ} (p : 0< ν)
    {ε : ℕ → ℝ} (a : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hd : 0≤ D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ D*m n)
    (hb : 0< B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (u : FixedProduct (ℓ*B)) (l : ℕ) (P₀ Q₀ P Q : RealPoly211)
    (w : ℝ → ℂ) (cw : ContDiff ℝ ∞ w) (sw : tsupport w ⊆ Ioo 0 B) :
    ∀ K i : ℕ,∀ δ : ℝ,0< δ → ∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,
      let W := hartreeEnergyRoot n (m n) p zero_le_one (a n) s
      ∀ η : ℝ,
      ∀ f,f=faceHessian W (η/n) ∨
        f=productInput W (wrappedWindow g n) B η u →
      ∀ x,x=(slabV195 W B (η/n) (halfSlots f) l).val ∨
        x=phaseV211 W B (η/n) (halfSlots f) l →
      ∀ y,y=x ∨ y=slots203 x (board211 P₀ Q₀ (energyDriftMatrix W)ᵀ) →
      let Z := state214 W (ε n) P Q K (start214 (l:=l) y) w
      ‖((n:ℝ)*ε n) • slabRead ν 1 (ε n) B (fun r =>
        complexObservable p zero_le_one (a n) W
          (symSlots ((3:ℂ) • selectedDrift W W⁻¹ (Z i r))))‖≤ δ := by
  have q := third218 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw sw
  simp only [read_eq218,Function.comp_apply,same_eq218] at q
  exact q

-- The remaining two-new-leg sum itself vanishes with the full n ε² factor.
example {m : ℕ → ℕ} [∀ n,NeZero (m n)] {ν ℓ B D : ℝ} (p : 0< ν)
    {ε : ℕ → ℝ} (a : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hd : 0≤ D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ D*m n)
    (hb : 0< B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (u : FixedProduct (ℓ*B)) (l : ℕ) (P₀ Q₀ P Q : RealPoly211)
    (w : ℝ → ℂ) (cw : ContDiff ℝ ∞ w) (sw : tsupport w ⊆ Ioo 0 B) :
    ∀ K i : ℕ,∀ δ : ℝ,0< δ → ∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,
      let W := hartreeEnergyRoot n (m n) p zero_le_one (a n) s
      ∀ η : ℝ,
      ∀ f,f=faceHessian W (η/n) ∨
        f=productInput W (wrappedWindow g n) B η u →
      ∀ x,x=(slabV195 W B (η/n) (halfSlots f) l).val ∨
        x=phaseV211 W B (η/n) (halfSlots f) l →
      ∀ y,y=x ∨ y=slots203 x (board211 P₀ Q₀ (energyDriftMatrix W)ᵀ) →
      let H := start214 (l:=l) y
      let Y := piece218 W (ε n) P Q K H w i
      let k := 2*(l+i)+3
      ‖((n:ℝ)*ε n^2) • slabRead ν 1 (ε n) B (fun r =>
          complexObservable p zero_le_one (a n) W (symSlots
            (((3:ℂ)*(((k:ℂ)+1)*((((k+3).factorial:ℝ)⁻¹:ℝ):ℂ))) •
              ∑ e : LegPair (k+3),∑ σ ∈ univ.filter (fun σ => latest196 σ e),
                markMap196 W e (permMap196 σ (Y r)))))‖≤ δ := by
  have q := third_new218 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw sw
  simp only [read_eq218,Function.comp_apply,part_apply218,pairFactor218,permWeight197] at q
  exact q

end
section
open SlabHeat3D.EulerSum SlabHeat3D.PacketTopology MeasureTheory Set Filter Finset
open scoped Matrix Matrix.Norms.L2Operator Topology SchwartzMap FourierTransform
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped ContDiff

open Classical

-- R24 (220), first line on the tower of (221).
example {m : ℕ → ℕ} [∀ n,NeZero (m n)] {ν ℓ B D : ℝ} (p : 0< ν)
    {ε : ℕ → ℝ} (a : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hd : 0≤ D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ D*m n)
    (lp : 0<ℓ) (hb : 0< B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (u : FixedProduct (ℓ*B)) (l : ℕ) (P₀ Q₀ P Q : RealPoly211)
    (w : ℝ → ℂ) (cw : ContDiff ℝ ∞ w) (sw : tsupport w ⊆ Ioo 0 B) :

    ∀ K : ℕ,∀ δ : ℝ,0< δ → ∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,
      let W := hartreeEnergyRoot n (m n) p zero_le_one (a n) s
      ∀ η : ℝ,
      ∀ f,f=faceHessian W (η/n) ∨
        f=productInput W (wrappedWindow g n) B η u →
      ∀ x,x=(slabV195 W B (η/n) (halfSlots f) l).val ∨
        x=phaseV211 W B (η/n) (halfSlots f) l →
      ∀ y,y=x ∨ y=slots203 x (board211 P₀ Q₀ (energyDriftMatrix W)ᵀ) →
      let H := start214 (l:=l) y
      let z := slotTower p zero_le_one (a n) B W W⁻¹
        (fun j => generator214 l K j (drift214 W (ε n) P Q))
        (fun t => w t • H) (cw.continuous.smul continuous_const)
      ‖(n:ℝ) • slabRead ν 1 (ε n) B (layerDown p zero_le_one (a n) (z 0))‖≤ δ :=
  first220 p a scale hd aspect lp hb g hg u l P₀ Q₀ P Q w cw sw

-- The adjacent descent in the second line, with the signed full return.
example {m : ℕ → ℕ} [∀ n,NeZero (m n)] {ν ℓ B D : ℝ} (p : 0< ν)
    {ε : ℕ → ℝ} (a : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hd : 0≤ D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ D*m n)
    (hb : 0< B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (u : FixedProduct (ℓ*B)) (l : ℕ) (P₀ Q₀ P Q : RealPoly211)
    (w : ℝ → ℂ) (cw : ContDiff ℝ ∞ w) (sw : tsupport w ⊆ Ioo 0 B) :

    ∀ K i : ℕ,∀ δ : ℝ,0< δ → ∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,
      let W := hartreeEnergyRoot n (m n) p zero_le_one (a n) s
      ∀ η : ℝ,
      ∀ f,f=faceHessian W (η/n) ∨
        f=productInput W (wrappedWindow g n) B η u →
      ∀ x,x=(slabV195 W B (η/n) (halfSlots f) l).val ∨
        x=phaseV211 W B (η/n) (halfSlots f) l →
      ∀ y,y=x ∨ y=slots203 x (board211 P₀ Q₀ (energyDriftMatrix W)ᵀ) →
      let H := start214 (l:=l) y
      let Z := state214 W (ε n) P Q K H w
      let z := slotTower p zero_le_one (a n) B W W⁻¹
        (fun j => generator214 l K j (drift214 W (ε n) P Q))
        (fun t => w t • H) (cw.continuous.smul continuous_const)
      ‖(n:ℝ) • slabRead ν 1 (ε n) B (layerDown p zero_le_one (a n) (z (i+1)))+
        ((n:ℝ)*ε n^2) • slabRead ν 1 (ε n) B (fun r =>
          complexObservable p zero_le_one (a n) W (slots203 (Z i r)
            ((6:ℝ) • (∫ t in Icc (0:ℝ) ((2*B+1)*n),returnMatrix203 W t))))‖≤ δ :=
  adjacent220 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw sw

end
section
open SlabHeat3D.EulerSum SlabHeat3D.PacketTopology MeasureTheory Set Filter Finset
open scoped Matrix Matrix.Norms.L2Operator Topology SchwartzMap FourierTransform
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped ContDiff

open Classical

-- R24 (220), the actual same-degree generator after replacing the mass shift.
example {m : ℕ → ℕ} [∀ n,NeZero (m n)] {ν ℓ B D : ℝ} (p : 0< ν)
    {ε : ℕ → ℝ} (a : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hd : 0≤ D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ D*m n)
    (hb : 0< B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (u : FixedProduct (ℓ*B)) (l : ℕ) (P₀ Q₀ P Q : RealPoly211)
    (w : ℝ → ℂ) (cw : ContDiff ℝ ∞ w) (sw : tsupport w ⊆ Ioo 0 B) :
    ∀ K i : ℕ,∀ δ : ℝ,0< δ → ∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,
      let W := hartreeEnergyRoot n (m n) p zero_le_one (a n) s
      ∀ η : ℝ,
      ∀ f,f=faceHessian W (η/n) ∨
        f=productInput W (wrappedWindow g n) B η u →
      ∀ x,x=(slabV195 W B (η/n) (halfSlots f) l).val ∨
        x=phaseV211 W B (η/n) (halfSlots f) l →
      ∀ y,y=x ∨ y=slots203 x (board211 P₀ Q₀ (energyDriftMatrix W)ᵀ) →
      let H := start214 (l:=l) y
      let Z := state214 W (ε n) P Q K H w
      ‖(n:ℝ) • slabRead ν 1 (ε n) B (fun r =>
        project220 p (a n) (2*(l+i)+2) (generatorMap213 p (a n) s (Z i r))-
        gradeMap213 p (a n) s
          (slots203 (Z i r) (energyDriftMatrix W)ᵀ+
            ε n • same218 W (2*(l+i)+1) (Z i r)+
            ε n^2 • slots203 (Z i r) ((6:ℝ) • kernel197 W 0 false)))‖≤ δ :=
  same_error220 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw sw

-- The original E_k of (220), up to the open-board operator in (205).
example {m : ℕ → ℕ} [∀ n,NeZero (m n)] {ν ℓ B D : ℝ} (p : 0< ν)
    {ε : ℕ → ℝ} (a : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hd : 0≤ D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ D*m n)
    (hb : 0< B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (u : FixedProduct (ℓ*B)) (l : ℕ) (P₀ Q₀ P Q : RealPoly211)
    (w : ℝ → ℂ) (cw : ContDiff ℝ ∞ w) (sw : tsupport w ⊆ Ioo 0 B) :
    ∀ K i : ℕ,∀ δ : ℝ,0< δ → ∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,
      let W := hartreeEnergyRoot n (m n) p zero_le_one (a n) s
      ∀ η : ℝ,
      ∀ f,f=faceHessian W (η/n) ∨
        f=productInput W (wrappedWindow g n) B η u →
      ∀ x,x=(slabV195 W B (η/n) (halfSlots f) l).val ∨
        x=phaseV211 W B (η/n) (halfSlots f) l →
      ∀ y,y=x ∨ y=slots203 x (board211 P₀ Q₀ (energyDriftMatrix W)ᵀ) →
      let H := start214 (l:=l) y
      let Z := state214 W (ε n) P Q K H w
      let z := slotTower p zero_le_one (a n) B W W⁻¹
        (fun j => generator214 l K j (drift214 W (ε n) P Q))
        (fun t => w t • H) (cw.continuous.smul continuous_const)
      let U := W
      let F := slabRead (n:=n) (M:=m n) ν 1 (ε n) B
      let O := complexObservable (d:=2*(l+i)+2) p zero_le_one (a n) U
      let E := fun r => (n:ℝ) • (O (slots203 (Z i r) (drift214 U (ε n) P Q))-
        layerSame p zero_le_one (a n) (z i) r)-
        (n:ℝ) • layerDown p zero_le_one (a n) (z (i+1)) r
      ‖F E-((n:ℝ)*ε n^2) • F (fun r => O (slots203 (Z i r)
        (board211 P Q (energyDriftMatrix U)ᵀ-((6:ℝ) • kernel197 U 0 false-
          (6:ℝ) • (∫ t in Icc (0:ℝ) ((2*B+1)*n),returnMatrix203 U t)))))‖≤ δ :=
  open_pair220 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw sw

-- R24 (220), full second line with the prescribed limit and bare periodic multiplier.
example {m : ℕ → ℕ} [∀ n,NeZero (m n)] {ν ℓ B D : ℝ} (p : 0< ν)
    {ε : ℕ → ℝ} (a : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hd : 0≤ D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ D*m n)
    (hb : 0< B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (u : FixedProduct (ℓ*B)) (l : ℕ) (P₀ Q₀ P Q : RealPoly211)
    (w : ℝ → ℂ) (cw : ContDiff ℝ ∞ w) (sw : tsupport w ⊆ Ioo 0 B) :
    ∀ K i : ℕ,∀ δ : ℝ,0< δ → ∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,
      let W := hartreeEnergyRoot n (m n) p zero_le_one (a n) s
      ∀ η : ℝ,
      ∀ f,f=faceHessian W (η/n) ∨
        f=productInput W (wrappedWindow g n) B η u →
      ∀ x,x=(slabV195 W B (η/n) (halfSlots f) l).val ∨
        x=phaseV211 W B (η/n) (halfSlots f) l →
      ∀ y,y=x ∨ y=slots203 x (board211 P₀ Q₀ (energyDriftMatrix W)ᵀ) →
      let H := start214 (l:=l) y
      let Z := state214 W (ε n) P Q K H w
      let z := slotTower p zero_le_one (a n) B W W⁻¹
        (fun j => generator214 l K j (drift214 W (ε n) P Q))
        (fun t => w t • H) (cw.continuous.smul continuous_const)
      let U := W
      let F := slabRead (n:=n) (M:=m n) ν 1 (ε n) B
      let O := complexObservable (d:=2*(l+i)+2) p zero_le_one (a n) U
      let E := fun r => (n:ℝ) • (O (slots203 (Z i r) (drift214 U (ε n) P Q))-
        layerSame p zero_le_one (a n) (z i) r)-
        (n:ℝ) • layerDown p zero_le_one (a n) (z (i+1)) r
      ‖F E-ℓ • F (fun r => O (slots203 (Z i r)
        (board211 P Q (bareSpin ν)ᵀ-D206 ν)))‖≤ δ :=
  second220 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw sw

end
section
open SlabHeat3D.EulerSum SlabHeat3D.PacketTopology MeasureTheory Set Filter Finset
open scoped Matrix Matrix.Norms.L2Operator Topology SchwartzMap FourierTransform
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped ContDiff

open Classical

-- R24 (220), third line for the state and its time derivative.
example {m : ℕ → ℕ} [∀ n,NeZero (m n)] {ν ℓ B D : ℝ} (p : 0< ν)
    {ε : ℕ → ℝ} (a : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hd : 0≤ D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ D*m n)
    (hb : 0< B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (u : FixedProduct (ℓ*B)) (l : ℕ) (P₀ Q₀ P Q : RealPoly211)
    (w : ℝ → ℂ) (cw : ContDiff ℝ ∞ w) (sw : tsupport w ⊆ Ioo 0 B) :
    ∀ K i : ℕ,∀ t : ℝ,0< t → ∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,∀ η : ℝ,
      ∀ f,f=faceHessian (hartreeEnergyRoot n (m n) p zero_le_one (a n) s) (η/n) ∨
        f=productInput (hartreeEnergyRoot n (m n) p zero_le_one (a n) s) (wrappedWindow g n) B η u →
      ∀ x,x=(slabV195 (hartreeEnergyRoot n (m n) p zero_le_one (a n) s) B (η/n) (halfSlots f) l).val ∨
        x=phaseV211 (hartreeEnergyRoot n (m n) p zero_le_one (a n) s) B (η/n) (halfSlots f) l →
      ∀ y,y=x ∨ y=slots203 x (board211 P₀ Q₀ (energyDriftMatrix (hartreeEnergyRoot n (m n) p zero_le_one (a n) s))ᵀ) →
      let H := start214 (l:=l) y
      let Z := state214 (hartreeEnergyRoot n (m n) p zero_le_one (a n) s) (ε n) P Q K H w
      ∀ r ∈ Icc (0:ℝ) B,∀ v,v=Z i r ∨ v=deriv (Z i) r →
        |(((2*(l+i)+4).factorial:ℝ)*(inner ℂ (pack204 v) (pack204 (slots203 v (ret218 (hartreeEnergyRoot n (m n) p zero_le_one (a n) s) B)))).re)-
          (((2*(l+i)+4).factorial:ℝ)*(inner ℂ (pack204 v) (pack204 (slots203 v (lossBoard220 ν)))).re)|≤ t := by
  simpa only [energy_re220] using third220 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw sw

-- R24 (220), fourth line for the state and its time derivative.
example {m : ℕ → ℕ} [∀ n,NeZero (m n)] {ν ℓ B D : ℝ} (p : 0< ν)
    {ε : ℕ → ℝ} (a : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hd : 0≤ D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ D*m n)
    (hb : 0< B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (u : FixedProduct (ℓ*B)) (l : ℕ) (P₀ Q₀ P Q : RealPoly211)
    (w : ℝ → ℂ) (cw : ContDiff ℝ ∞ w) (sw : tsupport w ⊆ Ioo 0 B) {δ : ℝ}
    (approx : ∀ (n M : ℕ) [NeZero M],‖D206 ν-board211 P Q
      ((bareSpin ν : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)ᵀ)‖≤ δ) :
    ∀ K i : ℕ,∀ t : ℝ,0< t → ∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,∀ η : ℝ,
      ∀ f,f=faceHessian (hartreeEnergyRoot n (m n) p zero_le_one (a n) s) (η/n) ∨
        f=productInput (hartreeEnergyRoot n (m n) p zero_le_one (a n) s) (wrappedWindow g n) B η u →
      ∀ x,x=(slabV195 (hartreeEnergyRoot n (m n) p zero_le_one (a n) s) B (η/n) (halfSlots f) l).val ∨
        x=phaseV211 (hartreeEnergyRoot n (m n) p zero_le_one (a n) s) B (η/n) (halfSlots f) l →
      ∀ y,y=x ∨ y=slots203 x (board211 P₀ Q₀ (energyDriftMatrix (hartreeEnergyRoot n (m n) p zero_le_one (a n) s))ᵀ) →
      let H := start214 (l:=l) y
      let Z := state214 (hartreeEnergyRoot n (m n) p zero_le_one (a n) s) (ε n) P Q K H w
      ∀ r ∈ Icc (0:ℝ) B,∀ v,v=Z i r ∨ v=deriv (Z i) r →
        (((2*(l+i)+4).factorial:ℝ)*(inner ℂ (pack204 v) (pack204 (slots203 v (board211 P Q (energyDriftMatrix (hartreeEnergyRoot n (m n) p zero_le_one (a n) s))ᵀ)))).re)≤
          -(((2*(l+i)+4).factorial:ℝ)*(inner ℂ (pack204 v) (pack204 (slots203 v (lossBoard220 ν)))).re)+
          ((2*(l+i)+4:ℕ):ℝ)*δ*(((2*(l+i)+4).factorial:ℝ)*layerSize v^2)+t := by
  simpa only [energy_re220] using fourth220 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw sw approx

end
section
open SlabHeat3D.EulerSum SlabHeat3D.PacketTopology MeasureTheory Set Filter Finset
open scoped Matrix Matrix.Norms.L2Operator Topology SchwartzMap FourierTransform
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped ContDiff

open Classical

-- R24 (221), last raise at the least geometric cutoff after K undamped levels.
example {m : ℕ → ℕ} [∀ n,NeZero (m n)] {ν ℓ B D : ℝ} (p : 0< ν)
    {ε : ℕ → ℝ} (a : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hd : 0≤ D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ D*m n)
    (hb : 0< B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (u : FixedProduct (ℓ*B)) (l : ℕ) (P₀ Q₀ P Q : RealPoly211)
    (w : ℝ → ℂ) (cw : ContDiff ℝ ∞ w) (sw : tsupport w ⊆ Ioo 0 B) :
    ∀ K : ℕ,∀ t : ℝ,0< t → ∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,∀ η : ℝ,
      ∀ f,f=faceHessian (hartreeEnergyRoot n (m n) p zero_le_one (a n) s) (η/n) ∨
        f=productInput (hartreeEnergyRoot n (m n) p zero_le_one (a n) s) (wrappedWindow g n) B η u →
      ∀ x,x=(slabV195 (hartreeEnergyRoot n (m n) p zero_le_one (a n) s) B (η/n) (halfSlots f) l).val ∨
        x=phaseV211 (hartreeEnergyRoot n (m n) p zero_le_one (a n) s) B (η/n) (halfSlots f) l →
      ∀ y,y=x ∨ y=slots203 x (board211 P₀ Q₀ (energyDriftMatrix (hartreeEnergyRoot n (m n) p zero_le_one (a n) s))ᵀ) →
      let H := start214 (l:=l) y
      let Z := state214 (hartreeEnergyRoot n (m n) p zero_le_one (a n) s) (ε n) P Q K H w
      let O := complexObservable p zero_le_one (a n) (hartreeEnergyRoot n (m n) p zero_le_one (a n) s) (d:=2*(l+(K+windowCount n))+4)
      ‖((n:ℝ)*ε n) • slabRead ν 1 (ε n) B
        (fun r => O (complexRaise (hartreeEnergyRoot n (m n) p zero_le_one (a n) s)⁻¹ (Z ((K+windowCount n)) r)))‖≤ t :=
  terminal221 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw sw

-- One summable bound for both projected contributions, by input index.
example {m : ℕ → ℕ} [∀ n,NeZero (m n)] {ν ℓ B D : ℝ} (p : 0< ν)
    {ε : ℕ → ℝ} (a : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hd : 0≤ D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ D*m n)
    (hb : 0< B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (u : FixedProduct (ℓ*B)) (l : ℕ) (P₀ Q₀ P Q : RealPoly211)
    (w : ℝ → ℂ) (cw : ContDiff ℝ ∞ w) (sw : tsupport w ⊆ Ioo 0 B) :
    ∀ K : ℕ,∃ d : ℕ → ℝ,(∀ i,0≤ d i) ∧ Summable d ∧
    ∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,∀ η : ℝ,
      ∀ f,f=faceHessian (hartreeEnergyRoot n (m n) p zero_le_one (a n) s) (η/n) ∨
        f=productInput (hartreeEnergyRoot n (m n) p zero_le_one (a n) s) (wrappedWindow g n) B η u →
      ∀ x,x=(slabV195 (hartreeEnergyRoot n (m n) p zero_le_one (a n) s) B (η/n) (halfSlots f) l).val ∨
        x=phaseV211 (hartreeEnergyRoot n (m n) p zero_le_one (a n) s) B (η/n) (halfSlots f) l →
      ∀ y,y=x ∨ y=slots203 x (board211 P₀ Q₀ (energyDriftMatrix (hartreeEnergyRoot n (m n) p zero_le_one (a n) s))ᵀ) →
      ∀ i≤ K+windowCount n,
      let U := hartreeEnergyRoot n (m n) p zero_le_one (a n) s
      let H := start214 (l:=l) y
      let Z := state214 U (ε n) P Q K H w
      let z := wave220 p (a n) s B P Q K H w cw.continuous
      let F := slabRead (n:=n) (M:=m n) ν 1 (ε n) B
      let S := fun i => (fun r => complexObservable p zero_le_one (a n) U
        ((n:ℝ) • slots203 (Z i r) (drift214 U (ε n) P Q)-damping214 l K i • Z i r))-
          (n:ℝ) • layerSame p zero_le_one (a n) (z i)
      let Dn := fun i => (n:ℝ) • layerDown p zero_le_one (a n) (z i)
      ‖F (S i)‖≤ d i ∧ ‖F (Dn i)‖≤ d i :=
  bounds221 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw sw

-- Fixed auxiliary parameters, large truncation, then large board.
-- The highest retained layer still receives the next descent.
example {m : ℕ → ℕ} [∀ n,NeZero (m n)] {ν ℓ B D : ℝ} (p : 0< ν)
    {ε : ℕ → ℝ} (a : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hd : 0≤ D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ D*m n)
    (lp : 0<ℓ) (hb : 0< B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (u : FixedProduct (ℓ*B)) (l : ℕ) (P₀ Q₀ P Q : RealPoly211)
    (w : ℝ → ℂ) (cw : ContDiff ℝ ∞ w) (sw : tsupport w ⊆ Ioo 0 B) :
    ∀ K : ℕ,∀ t : ℝ,0< t → ∀ᶠ J : ℕ in atTop,
    ∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,∀ η : ℝ,
      ∀ f,f=faceHessian (hartreeEnergyRoot n (m n) p zero_le_one (a n) s) (η/n) ∨
        f=productInput (hartreeEnergyRoot n (m n) p zero_le_one (a n) s) (wrappedWindow g n) B η u →
      ∀ x,x=(slabV195 (hartreeEnergyRoot n (m n) p zero_le_one (a n) s) B (η/n) (halfSlots f) l).val ∨
        x=phaseV211 (hartreeEnergyRoot n (m n) p zero_le_one (a n) s) B (η/n) (halfSlots f) l →
      ∀ y,y=x ∨ y=slots203 x (board211 P₀ Q₀ (energyDriftMatrix (hartreeEnergyRoot n (m n) p zero_le_one (a n) s))ᵀ) →
      let U := hartreeEnergyRoot n (m n) p zero_le_one (a n) s
      let H := start214 (l:=l) y
      let Z := state214 U (ε n) P Q K H w
      let z := wave220 p (a n) s B P Q K H w cw.continuous
      let F := slabRead (n:=n) (M:=m n) ν 1 (ε n) B
      let S := fun i => (fun r => complexObservable p zero_le_one (a n) U
        ((n:ℝ) • slots203 (Z i r) (drift214 U (ε n) P Q)-damping214 l K i • Z i r))-
          (n:ℝ) • layerSame p zero_le_one (a n) (z i)
      let Dn := fun i => (n:ℝ) • layerDown p zero_le_one (a n) (z i)
      ‖F (fun r => complexObservable p zero_le_one (a n) U (w r • y))+
        ∑ i ∈ Finset.range J,F (S i-Dn (i+1))‖≤ t :=
  physical221 p a scale hd aspect lp hb g hg u l P₀ Q₀ P Q w cw sw

end
section
open SlabHeat3D.EulerSum SlabHeat3D.PacketTopology MeasureTheory Set Filter Finset
open scoped Matrix Matrix.Norms.L2Operator Topology SchwartzMap FourierTransform
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped ContDiff

open Classical

-- R24 §6, board limit after choosing the finite truncation.
example {m : ℕ → ℕ} [∀ n,NeZero (m n)] {ν ℓ B D α δ : ℝ} (p : 0< ν)
    {ε : ℕ → ℝ} (a : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hd : 0≤ D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ D*m n)
(hb : 0< B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (u : FixedProduct (ℓ*B)) (l : ℕ) (P₀ Q₀ P Q : RealPoly211)
    (w : ℝ → ℂ) (cw : ContDiff ℝ ∞ w) (sw : tsupport w ⊆ Ioo 0 B) (K : ℕ)
    (y : ∀ n,ComplexSlots (SlabCoord (Site n (m n))) (layerPred l+3)) (hy : ∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,∃ η : ℝ,∃ f,
    (f=faceHessian (hartreeEnergyRoot n (m n) p zero_le_one (a n) s) (η/n) ∨
      f=productInput (hartreeEnergyRoot n (m n) p zero_le_one (a n) s) (wrappedWindow g n) B η u) ∧
    ∃ x,(x=(slabV195 (hartreeEnergyRoot n (m n) p zero_le_one (a n) s) B (η/n) (halfSlots f) l).val ∨
      x=phaseV211 (hartreeEnergyRoot n (m n) p zero_le_one (a n) s) B (η/n) (halfSlots f) l) ∧
    (y n=x ∨ y n=slots203 x (board211 P₀ Q₀ (energyDriftMatrix (hartreeEnergyRoot n (m n) p zero_le_one (a n) s))ᵀ)))
    (lp : 0<ℓ) (ap : 0≤ α) (dp : 0≤ δ)
    (approx : ∀ (n M : ℕ) [NeZero M],‖D206 ν-board211 P Q
      ((bareSpin ν : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)ᵀ)‖≤ δ) :
    ∀ t : ℝ,0< t → ∀ᶠ J : ℕ in atTop,∀ᶠ n in atTop,
      target222 p a B l y w n≤ t+gradeCost220 B*Real.exp (α*B)*
        (∑ i ∈ range J,(damping214 l K i+ℓ*δ*((2*(l+i)+4:ℕ):ℝ))*norm222 B α (path222 p a l P Q K y w n i)) :=
  cut222 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw sw K y hy lp ap dp approx

-- R24 (222), the same subsequence for both integrals, with the original readout.
example {m : ℕ → ℕ} [∀ n,NeZero (m n)] {ν ℓ B D α δ : ℝ} (p : 0< ν)
    {ε : ℕ → ℝ} (a : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hd : 0≤ D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ D*m n)
(hb : 0< B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (u : FixedProduct (ℓ*B)) (l : ℕ) (P₀ Q₀ P Q : RealPoly211)
    (w : ℝ → ℂ) (cw : ContDiff ℝ ∞ w) (sw : tsupport w ⊆ Ioo 0 B) (K : ℕ)
    (y : ∀ n,ComplexSlots (SlabCoord (Site n (m n))) (layerPred l+3)) (hy : ∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,∃ η : ℝ,∃ f,
    (f=faceHessian (hartreeEnergyRoot n (m n) p zero_le_one (a n) s) (η/n) ∨
      f=productInput (hartreeEnergyRoot n (m n) p zero_le_one (a n) s) (wrappedWindow g n) B η u) ∧
    ∃ x,(x=(slabV195 (hartreeEnergyRoot n (m n) p zero_le_one (a n) s) B (η/n) (halfSlots f) l).val ∨
      x=phaseV211 (hartreeEnergyRoot n (m n) p zero_le_one (a n) s) B (η/n) (halfSlots f) l) ∧
    (y n=x ∨ y n=slots203 x (board211 P₀ Q₀ (energyDriftMatrix (hartreeEnergyRoot n (m n) p zero_le_one (a n) s))ᵀ)))
    (lp : 0<ℓ) (ap : 0≤ α) (dp : 0≤ δ)
    (approx : ∀ (n M : ℕ) [NeZero M],‖D206 ν-board211 P Q
      ((bareSpin ν : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)ᵀ)‖≤ δ) :
    let z := fun n => ‖slabRead ν 1 (ε n) B (fun r =>
      complexObservable p zero_le_one (a n) (root222 (m:=m) p a n) (w r • y n))‖
    let Z := fun n i => state214 (root222 (m:=m) p a n) (ε n) P Q K
      (start214 (l:=l) (y n)) w i
    ∃ φ : ℕ → ℕ,StrictMono φ ∧ Tendsto (z ∘ φ) atTop (𝓝 (limsup z atTop)) ∧
      ∃ N L : ℕ → ℝ,(∀ i,0≤ N i ∧
        Tendsto (fun n => norm222 B α (Z (φ n) i)) atTop (𝓝 (N i)) ∧
        Tendsto (fun n => ∫ r in Icc (0:ℝ) B,Real.exp (-2*α*r)*
          (energy220 (Z (φ n) i r) (Z (φ n) i r)+
           energy220 (deriv (Z (φ n) i) r) (deriv (Z (φ n) i) r))) atTop (𝓝 (N i^2)) ∧
        Tendsto (fun n => ∫ r in Icc (0:ℝ) B,ℓ*Real.exp (-2*α*r)*
          (energy220 (Z (φ n) i r) (slots203 (Z (φ n) i r) (lossBoard220 ν))+
           energy220 (deriv (Z (φ n) i) r)
             (slots203 (deriv (Z (φ n) i) r) (lossBoard220 ν)))) atTop (𝓝 (L i))) ∧
      Summable (fun i => (damping214 l K i+ℓ*δ*((2*(l+i)+4:ℕ):ℝ))*N i) ∧
      limsup z atTop≤ gradeCost220 B*Real.exp (α*B)*(∑' i,(damping214 l K i+ℓ*δ*((2*(l+i)+4:ℕ):ℝ))*N i) :=
  physical222 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw sw K y hy lp ap dp approx

end
section
open SlabHeat3D.EulerSum SlabHeat3D.PacketTopology MeasureTheory Set Filter Finset
open scoped Matrix Matrix.Norms.L2Operator Topology SchwartzMap FourierTransform
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped ContDiff

open Classical

-- R24 (223), with b still equal to n ε² in both comparisons.
example {m : ℕ → ℕ} [∀ n,NeZero (m n)] {ν ℓ B D : ℝ} (p : 0< ν)
    {ε : ℕ → ℝ} (a : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hd : 0≤ D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ D*m n)
    (hb : 0< B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (u : FixedProduct (ℓ*B)) (l : ℕ) (P₀ Q₀ P Q : RealPoly211)
    (w : ℝ → ℂ) (cw : ContDiff ℝ ∞ w) (sw : tsupport w ⊆ Ioo 0 B) (K : ℕ)
    (y : ∀ n,ComplexSlots (SlabCoord (Site n (m n))) (layerPred l+3)) (hy : ∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,∃ η : ℝ,∃ f,
    (f=faceHessian (hartreeEnergyRoot n (m n) p zero_le_one (a n) s) (η/n) ∨
      f=productInput (hartreeEnergyRoot n (m n) p zero_le_one (a n) s) (wrappedWindow g n) B η u) ∧
    ∃ x,(x=(slabV195 (hartreeEnergyRoot n (m n) p zero_le_one (a n) s) B (η/n) (halfSlots f) l).val ∨
      x=phaseV211 (hartreeEnergyRoot n (m n) p zero_le_one (a n) s) B (η/n) (halfSlots f) l) ∧
    (y n=x ∨ y n=slots203 x (board211 P₀ Q₀ (energyDriftMatrix (hartreeEnergyRoot n (m n) p zero_le_one (a n) s))ᵀ)))
    (lp : 0<ℓ) (i : ℕ) {t : ℝ} (tp : 0< t) :
    ∀ᶠ n in atTop,∀ r ∈ Icc (0:ℝ) B,
      let U := root222 (m:=m) p a n
      let Z := path222 p a l P Q K y w n
      let b := (n:ℝ)*ε n^2
      (let v := (n:ℝ)*ε n*energy220 (Z (i+1) r) (complexRaise U⁻¹ (Z i r))
       let a₁ := energy220 (Z i r) (slots203 (Z i r) (ret218 U B))
       let a₂ := energy220 (Z i r) (slots203 (Z i r) (lossBoard220 ν))
       |v-b*a₁|≤ t ∧ |v-b*a₂|≤ t ∧ |v-ℓ*a₂|≤ t) ∧
      (let v := (n:ℝ)*ε n*energy220 (deriv (Z (i+1)) r) (complexRaise U⁻¹ (deriv (Z i) r))
       let a₁ := energy220 (deriv (Z i) r) (slots203 (deriv (Z i) r) (ret218 U B))
       let a₂ := energy220 (deriv (Z i) r) (slots203 (deriv (Z i) r) (lossBoard220 ν))
       |v-b*a₁|≤ t ∧ |v-b*a₂|≤ t ∧ |v-ℓ*a₂|≤ t) :=
  time223 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw sw K y hy lp i tp

-- The weighted source for (224) tends to the very same L i as in (222).
example {m : ℕ → ℕ} [∀ n,NeZero (m n)] {ν ℓ B D α δ : ℝ} (p : 0< ν)
    {ε : ℕ → ℝ} (a : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hd : 0≤ D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ D*m n)
    (hb : 0< B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (u : FixedProduct (ℓ*B)) (l : ℕ) (P₀ Q₀ P Q : RealPoly211)
    (w : ℝ → ℂ) (cw : ContDiff ℝ ∞ w) (sw : tsupport w ⊆ Ioo 0 B) (K : ℕ)
    (y : ∀ n,ComplexSlots (SlabCoord (Site n (m n))) (layerPred l+3)) (hy : ∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,∃ η : ℝ,∃ f,
    (f=faceHessian (hartreeEnergyRoot n (m n) p zero_le_one (a n) s) (η/n) ∨
      f=productInput (hartreeEnergyRoot n (m n) p zero_le_one (a n) s) (wrappedWindow g n) B η u) ∧
    ∃ x,(x=(slabV195 (hartreeEnergyRoot n (m n) p zero_le_one (a n) s) B (η/n) (halfSlots f) l).val ∨
      x=phaseV211 (hartreeEnergyRoot n (m n) p zero_le_one (a n) s) B (η/n) (halfSlots f) l) ∧
    (y n=x ∨ y n=slots203 x (board211 P₀ Q₀ (energyDriftMatrix (hartreeEnergyRoot n (m n) p zero_le_one (a n) s))ᵀ)))
    (lp : 0<ℓ) (ap : 0≤ α) (dp : 0≤ δ)
    (approx : ∀ (n M : ℕ) [NeZero M],‖D206 ν-board211 P Q
      ((bareSpin ν : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)ᵀ)‖≤ δ) :
    let z := fun n => ‖slabRead ν 1 (ε n) B (fun r =>
      complexObservable p zero_le_one (a n) (root222 (m:=m) p a n) (w r • y n))‖
    let Z := fun n i => state214 (root222 (m:=m) p a n) (ε n) P Q K
      (start214 (l:=l) (y n)) w i
    ∃ φ : ℕ → ℕ,StrictMono φ ∧ Tendsto (z ∘ φ) atTop (𝓝 (limsup z atTop)) ∧
      ∃ N L : ℕ → ℝ,(∀ i,0≤ N i ∧
        Tendsto (fun n => norm222 B α (Z (φ n) i)) atTop (𝓝 (N i)) ∧
        Tendsto (fun n => ∫ r in Icc (0:ℝ) B,Real.exp (-2*α*r)*
          (energy220 (Z (φ n) i r) (Z (φ n) i r)+
           energy220 (deriv (Z (φ n) i) r) (deriv (Z (φ n) i) r))) atTop (𝓝 (N i^2)) ∧
        Tendsto (fun n => ∫ r in Icc (0:ℝ) B,ℓ*Real.exp (-2*α*r)*
          (energy220 (Z (φ n) i r) (slots203 (Z (φ n) i r) (lossBoard220 ν))+
           energy220 (deriv (Z (φ n) i) r)
             (slots203 (deriv (Z (φ n) i) r) (lossBoard220 ν)))) atTop (𝓝 (L i)) ∧
        Tendsto (fun n =>
          let U := root222 (m:=m) p a (φ n)
          let x := Z (φ n) i
          let v := Z (φ n) (i+1)
          ∫ r in Icc (0:ℝ) B,Real.exp (-2*α*r)*
            ((φ n:ℝ)*ε (φ n)*energy220 (v r) (complexRaise U⁻¹ (x r))+
             (φ n:ℝ)*ε (φ n)*energy220 (deriv v r) (complexRaise U⁻¹ (deriv x r))))
          atTop (𝓝 (L i))) ∧
      Summable (fun i => (damping214 l K i+ℓ*δ*((2*(l+i)+4:ℕ):ℝ))*N i) ∧
      limsup z atTop≤ gradeCost220 B*Real.exp (α*B)*(∑' i,(damping214 l K i+ℓ*δ*((2*(l+i)+4:ℕ):ℝ))*N i) :=
  physical223 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw sw K y hy lp ap dp approx

end
section
open SlabHeat3D.EulerSum SlabHeat3D.PacketTopology MeasureTheory Set Filter Finset
open scoped Matrix Matrix.Norms.L2Operator Topology SchwartzMap FourierTransform
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped ContDiff

open Classical

-- R24 (224), separate the seed and successor branches. The same C works
-- before choosing the auxiliary polynomial, K, the time weight or the tolerance.
example {m : ℕ → ℕ} [∀ n,NeZero (m n)] {ν ℓ B D : ℝ} (p : 0< ν)
    {ε : ℕ → ℝ} (a : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hd : 0≤ D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ D*m n)
(lp : 0<ℓ) (hb : 0< B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (u : FixedProduct (ℓ*B)) (l : ℕ) (P₀ Q₀ : RealPoly211)
    (w : ℝ → ℂ) (cw : ContDiff ℝ ∞ w) (sw : tsupport w ⊆ Ioo 0 B) :
    ∃ C : ℝ,0≤ C ∧ ∀ (y : ∀ n,ComplexSlots (SlabCoord (Site n (m n))) (layerPred l+3)),(∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,∃ η : ℝ,∃ f,
    (f=faceHessian (hartreeEnergyRoot n (m n) p zero_le_one (a n) s) (η/n) ∨
      f=productInput (hartreeEnergyRoot n (m n) p zero_le_one (a n) s) (wrappedWindow g n) B η u) ∧
    ∃ x,(x=(slabV195 (hartreeEnergyRoot n (m n) p zero_le_one (a n) s) B (η/n) (halfSlots f) l).val ∨
      x=phaseV211 (hartreeEnergyRoot n (m n) p zero_le_one (a n) s) B (η/n) (halfSlots f) l) ∧
    (y n=x ∨ y n=slots203 x (board211 P₀ Q₀ (energyDriftMatrix (hartreeEnergyRoot n (m n) p zero_le_one (a n) s))ᵀ))) →
      ∀ (α δ : ℝ),0≤ α → 0≤ δ → ∀ (K : ℕ) (P Q : RealPoly211),
      (∀ (n M : ℕ) [NeZero M],‖D206 ν-board211 P Q
        ((bareSpin ν : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)ᵀ)‖≤ δ) →
      ∃ N L : ℕ → ℝ,
        ((α+damping214 l K 0-ℓ*δ*((2*(l+0)+4:ℕ):ℝ))*N 0^2+L 0≤ C*N 0) ∧
        (∀ i,(α+damping214 l K (i+1)-ℓ*δ*((2*(l+(i+1))+4:ℕ):ℝ))*N (i+1)^2+
          L (i+1)≤ L i) ∧
        (∀ i,0≤ N i ∧ 0≤ L i ∧ L i≤ℓ*‖(⟨loss208 ν,loss_cont208 p⟩ : C(SlabWave,ℝ))‖*((2*(l+i)+4:ℕ):ℝ)*N i^2) ∧
        Summable (fun i => (damping214 l K i+ℓ*δ*((2*(l+i)+4:ℕ):ℝ))*N i) ∧
        limsup (fun n => ‖slabRead ν 1 (ε n) B (fun r => complexObservable p zero_le_one (a n)
          (root222 (m:=m) p a n) (w r • y n))‖) atTop≤
          gradeCost220 B*Real.exp (α*B)*(∑' i,(damping214 l K i+ℓ*δ*((2*(l+i)+4:ℕ):ℝ))*N i) := by
  obtain ⟨C,cp,h⟩ := physical224 p a scale hd aspect lp hb g hg u l P₀ Q₀ w cw sw
  refine ⟨C,cp,?_⟩
  intro y hy α δ ap dp K P Q approx
  obtain ⟨N,L,r,sm,b⟩ := h y hy α δ ap dp K P Q approx
  exact ⟨N,L,(r 0).2.1,fun i => (r (i+1)).2.1,fun i => ⟨(r i).1,(r i).2.2⟩,sm,b⟩

-- R24 (225), retaining the original readout, both recursions and the cutoff order.
example {m : ℕ → ℕ} [∀ n,NeZero (m n)] {ν ℓ B D α : ℝ} (p : 0< ν)
    {ε : ℕ → ℝ} (a : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hd : 0≤ D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ D*m n)
(lp : 0<ℓ) (hb : 0< B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (u : FixedProduct (ℓ*B)) (l : ℕ) (P₀ Q₀ : RealPoly211)
    (w : ℝ → ℂ) (cw : ContDiff ℝ ∞ w) (sw : tsupport w ⊆ Ioo 0 B)
    (ap : 0< α) :
    let c := ℓ*‖(⟨loss208 ν,loss_cont208 p⟩ : C(SlabWave,ℝ))‖
    ∃ C : ℝ,0≤ C ∧ ∀ K : ℕ,∃ δ : ℝ,0< δ ∧ δ≤1/((K:ℝ)+1)^2 ∧
      (∀ i,ℓ*δ*((2*(l+i)+4:ℕ):ℝ)≤(α+damping214 l K i)/2) ∧
      ∀ (y : ∀ n,ComplexSlots (SlabCoord (Site n (m n))) (layerPred l+3)),(∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,∃ η : ℝ,∃ f,
    (f=faceHessian (hartreeEnergyRoot n (m n) p zero_le_one (a n) s) (η/n) ∨
      f=productInput (hartreeEnergyRoot n (m n) p zero_le_one (a n) s) (wrappedWindow g n) B η u) ∧
    ∃ x,(x=(slabV195 (hartreeEnergyRoot n (m n) p zero_le_one (a n) s) B (η/n) (halfSlots f) l).val ∨
      x=phaseV211 (hartreeEnergyRoot n (m n) p zero_le_one (a n) s) B (η/n) (halfSlots f) l) ∧
    (y n=x ∨ y n=slots203 x (board211 P₀ Q₀ (energyDriftMatrix (hartreeEnergyRoot n (m n) p zero_le_one (a n) s))ᵀ))) →
      ∃ N L : ℕ → ℝ,(∀ i,0≤ N i ∧ 0≤ L i) ∧
        (N 0≤2*C/α ∧ L 0≤ C*(2*C/α)) ∧
        (∀ i,let d := α+damping214 l K (i+1)
             let j := ((2*(l+(i+1))+4:ℕ):ℝ)
             L (i+1)≤ L i/(1+d/(2*(c*j))) ∧ N (i+1)^2≤2*L i/d) ∧
        Summable (fun i => (damping214 l K i+ℓ*δ*((2*(l+i)+4:ℕ):ℝ))*N i) ∧
        limsup (fun n => ‖slabRead ν 1 (ε n) B (fun r => complexObservable p zero_le_one (a n)
          (root222 (m:=m) p a n) (w r • y n))‖) atTop≤
          gradeCost220 B*Real.exp (α*B)*(∑' i,(damping214 l K i+ℓ*δ*((2*(l+i)+4:ℕ):ℝ))*N i) :=
  physical225 p a scale hd aspect lp hb g hg u l P₀ Q₀ w cw sw ap

end
section
open SlabHeat3D.EulerSum SlabHeat3D.PacketTopology MeasureTheory Set Filter Finset
open scoped Matrix Matrix.Norms.L2Operator Topology SchwartzMap FourierTransform
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped ContDiff

open Classical

-- R24 (226), first omitted layer K+1, retaining L K in the estimate.
example {a c ℓ δ : ℝ} {l K : ℕ} (ap : 0< a) (cp : 0< c) (lp : 0≤ℓ) (dp : δ≤1)
    {N L : ℕ → ℝ} (np : ∀ i,0≤ N i) (pos : ∀ i,0≤ L i)
    (step : (∀ i,let d := a+damping214 l K (i+1)
           let j := ((2*(l+(i+1))+4:ℕ):ℝ)
           L (i+1)≤ L i/(1+d/(2*(c*j))) ∧ N (i+1)^2≤2*L i/d)) (sm : Summable (fun i => (damping214 l K i+ℓ*δ*((2*(l+i)+4:ℕ):ℝ))*N i)) :
    (∑' h,let i := h+(K+1)
          (damping214 l K i+ℓ*δ*((2*(l+i)+4:ℕ):ℝ))*N i)≤
      tailCost226 l ℓ c*Real.sqrt (((K:ℝ)+1)*L K) :=
  tail226 ap cp lp dp np pos step sm

-- One bound on the complete (222) cost before choosing K or the subsequence.
example {a c ℓ U V : ℝ} (l : ℕ) (lp : 0≤ℓ) (cp : 0< c) (large : 40*c+1< a)
    (up : 0≤ U) (vp : 0≤ V) :
    ∃ C : ℝ,0≤ C ∧ ∀ (K : ℕ) (δ : ℝ),0≤ δ → δ≤1/((K:ℝ)+1)^2 →
      ∀ N L : ℕ → ℝ,(∀ i,0≤ N i ∧ 0≤ L i) → (N 0≤ U ∧ L 0≤ V) →
        (∀ i,let d := a+damping214 l K (i+1)
           let j := ((2*(l+(i+1))+4:ℕ):ℝ)
           L (i+1)≤ L i/(1+d/(2*(c*j))) ∧ N (i+1)^2≤2*L i/d) → Summable (fun i => (damping214 l K i+ℓ*δ*((2*(l+i)+4:ℕ):ℝ))*N i) →
        (∑' i,(damping214 l K i+ℓ*δ*((2*(l+i)+4:ℕ):ℝ))*N i)≤ C*(1/((K:ℝ)+1)^2) :=
  cost226 l lp cp large up vp

-- R24 (211) with the actual source, time B*n, frequency η/n and full D action.
example {m : ℕ → ℕ} [∀ n,NeZero (m n)] {ν ℓ B D : ℝ} (p : 0< ν)
    {ε : ℕ → ℝ} (a : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hd : 0≤ D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ D*m n)
    (lp : 0<ℓ) (hb : 0< B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (u : FixedProduct (ℓ*B)) (l : ℕ) (η : ℝ) :
    ∀ t : ℝ,0< t → ∀ᶠ n in atTop,∃ s : 3*ε n< ν^4,
      let U := hartreeEnergyRoot n (m n) p zero_le_one (a n) s
      ∀ f,f=faceHessian U (η/n) ∨ f=productInput U (wrappedWindow g n) B η u →
      ∀ x,x=(slabV195 U B (η/n) (halfSlots f) l).val ∨
        x=phaseV211 U B (η/n) (halfSlots f) l →
        ‖sourceRead ν 1 (ε n) (B*n) (η/n)
          (physicalGrade p zero_le_one (a n) U (symSlots x))‖< t ∧
        ‖sourceRead ν 1 (ε n) (B*n) (η/n)
          (physicalGrade p zero_le_one (a n) U (symSlots (slots203 x (D206 ν))))‖< t :=
  physical211 p a scale hd aspect lp hb g hg u l η

end

section
open SlabHeat3D.EulerSum
open scoped Topology
variable {m : ℕ → ℕ} [∀ n, NeZero (m n)] {ε : ℕ → ℝ} {D ℓ α δ B : ℝ}

/-- R24 (227). No test list, width limit, or assumed harmonic-to-kinetic
matching. The observation is free minus interacting, in area units. -/
example (a : ∀ n,0≤ ε n) (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hd : 0≤ D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ D*m n)
    (hl : 0<ℓ) (ha : 0< α) (d : 0< δ) (hB : δ≤ B) :
    Tendsto (fun n => if s : 3*ε n<(1:ℝ)^4 then
      middleReading (α*ε n^2) (δ*n) (B*n)
        (faceCorrelationGap (hartreeEnergyRoot n (m n) zero_lt_one zero_le_one (a n) s) 1 (ε n))
      else 0) atTop (𝓝 (bathWindowGap 1 ℓ α δ B (drivenSourceField zero_lt_one ℓ B))) :=
  r24_227 zero_lt_one a scale hd aspect hl ha d hB

/-- R25 immediately before (233) for the unmodified biased heat law. -/
example {n M : ℕ} [NeZero M] (hn : 0< n) {e : ℝ} (he : 0< e)
    {s t : ℝ} (hs : 0< s) (ht : 0< t) :
    let J := fun u : ℝ =>
      deriv (meanPhysicalHeat n M 1 1 e u.toNNReal) 0/((M:ℝ)^2*u)
    |Real.sqrt (t*J ((1/e^2)*t))-Real.sqrt (s*J ((1/e^2)*s))|≤ Real.sqrt (|t-s|/2) :=
  flux233_modulus (M:=M) zero_lt_one he.le hn (c:=1/e^2) (by positivity) hs ht

/-- M5, R25 §3. The difference limit uses the original heat,
with the fixed positive kinetic endpoints. No (232) premise. -/
example {u : ℝ} (a : ∀ n,0≤ ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hd : 0≤ D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤ D*m n)
    (hl : 0<ℓ) (hu : 0< u) (hB : u≤ℓ*B) :
    let V := fun (n : ℕ) (t : ℝ) =>
      let T := t/ε n^2
      deriv (fun d => ∫ z,recordQ 1 1 (ε n) T.toNNReal (microPath 1 1 (ε n) d z)
        ∂preparedLaw n (m n) 1 1 (ε n)) 0/((m n:ℝ)^2*T)
    Tendsto (fun n => ∫ t in u..ℓ*B,((t*Real.exp (-t):ℝ):ℂ)*
      (harmonicScaled233 (m:=m) zero_lt_one a n t-(V n t:ℂ))) atTop
      (𝓝 (∫ t in u..ℓ*B,((t*Real.exp (-t):ℝ):ℂ)*
        (bathAverage 1 (freeExit 1 ℓ) t-
          bathAverage 1 (drivenExit 1 ℓ (drivenSourceField zero_lt_one ℓ B)) t))) :=
  fixed_gap233 zero_lt_one a scale hd aspect hl hu hB

end

section
open PacketTopology
/-- R25 (232), second equality. Position is X = x/ℓ. Writing both
symbols here checks the factor ℓ in storage and the sign of velocity. -/
example {ℓ T : ℝ} (hl : 0<ℓ) :
    let w := fun x : PacketPoint => ((1/2-x.1 : ℝ):ℂ)
    let v := fun x : PacketPoint => (((fourier 1 x.2.1).im/bareFrequency 1 x : ℝ):ℂ)
    ((ℓ:ℂ)*zeroCollisionPair 1 ℓ T w+(∫ t in Ioc 0 T,zeroCollisionPair 1 ℓ t v))/(T:ℂ)
      = bathAverage 1 (freeExit 1 ℓ) T :=
  free_bath232 zero_lt_one hl T

end

/-- R25 (229) in the original area normalization, with both Hessians
evaluated on the same finite-time bracket. -/
example {n M : ℕ} [NeZero M] (hn : 0< n) {ε T : ℝ} (a : 0≤ ε)
    (s : 3*ε<(1:ℝ)^4) (ht : 0< T) :
    let V := hartreeEnergyRoot n M zero_lt_one zero_le_one a s
    let E := fun t => reversedQuadraticTrace (bracket230 V t) (storageMat229 V)
    let I := fun t => reversedQuadraticTrace (bracket230 V t) (currentMat229 V)
    1/2-tentReading (harmonicCorr233 V) T =
      (((n:ℂ)+1)*E T+((n:ℂ)+1)/n*(∫ t in (0:ℝ)..T,I t))/(T:ℂ) :=
  harmonic_trace229 zero_lt_one a s hn ht

section
open Filter PacketTopology
open scoped Topology
/-- Equation (cross), R25 (233). The response is the derivative at
zero bias of the heat of the original slab started in preparedLaw.
The prescribed outgoing field is taken on the observation interval. -/
example {m : ℕ → ℕ} [∀ n, NeZero (m n)] {ε : ℕ → ℝ}
    {ℓ D u v : ℝ} (a : ∀ n, 0≤ ε n) (hl : 0<ℓ)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hd : 0≤ D) (aspect : ∀ᶠ n : ℕ in atTop, (n:ℝ)≤ D*m n)
    (hu : 0< u) (hv : u< v) :
    TendstoUniformlyOn (fun n t =>
      let T := t/ε n^2
      let Q := fun d => ∫ z,recordQ 1 1 (ε n) T.toNNReal
        (microPath 1 1 (ε n) d z) ∂preparedLaw n (m n) 1 1 (ε n)
      ((deriv Q 0/((m n:ℝ)^2*T):ℝ):ℂ))
      (fun t =>
        let H := drivenExit 1 ℓ (drivenSourceField zero_lt_one ℓ (t/ℓ))
        (∫ s in Ioc 0 t,∫ w,exitFactor 1 w*(impactSign (exitSide w)/2-H (s,w)) ∂waveLaw)/(t:ℂ))
      atTop (Icc u v) :=
  r25_233 zero_lt_one a scale hd aspect hl hu hv
end

/-! M2, paper §4.2: (record) for the original bath heat with any smooth
temperate trial `p`, `z=B-𝒦p`, `g=1/2-⟨B,p⟩`, and the time `T=ns`. -/
example {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0< ν) (hg : 0≤ g) (hε : 0≤ ε) (hn : 0< n)
    {p : Phase n M → ℝ} (hp : Function.HasTemperateGrowth p) {s : ℝ≥0} (hs : 0< s) :
    let T : ℝ≥0 := n*s
    let G := gibbs n M ν g ε
    let B := fun x : Phase n M => Real.sqrt ((n:ℝ)/(M:ℝ)^2)*sigma x.2
    let z := fun x => B x-(-(n:ℝ)*generator ν g ε 0 p x)
    let V := (∫ w,(recordQ ν g ε T (microPath ν g ε 0 w))^2 ∂preparedLaw n M ν g ε)/(2*(M:ℝ)^2*(T:ℝ))
    let N := fun f : Phase n M → ℝ => Real.sqrt (∫ x,f x^2 ∂G)
    |V-(1/2-∫ x,B x*p x ∂G)|≤2*N p^2/(s:ℝ)+3*N p*N z+(s:ℝ)*N z^2/2 := by
  intro T G B z V N
  have hz : z=transitTrialResidual ν g ε p := by
    funext x; simp only [z,B,transitTrialResidual,transitSource,area]; ring
  have h := physical_two_slot_record hν hg hε hn hp hs
  simp only [area] at h
  rw [hz]; exact h

/-- M2, paper (budget), for the bath and every section in the window `1≤ a≤ s≤ b`. -/
example {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0< ν) (hg : 0≤ g) (hε : 0≤ ε) (hε1 : ε≤1) (hn : 0< n)
    {p : Phase n M → ℝ} (hp : Function.HasTemperateGrowth p) {C δ : ℝ} (hδ : 0≤ δ)
    (hNp : gibbsNorm ν g ε p≤ C) (hNz : gibbsNorm ν g ε (transitTrialResidual ν g ε p)≤ C*δ)
    (𝒢 : ℝ) {a b : ℝ} (ha : 1≤ a) (s : ℝ≥0) (has : a≤(s:ℝ)) (hsb : (s:ℝ)≤ b) (j : Fin n) :
    let T : ℝ≥0 := n*s
    let μ := preparedLaw n M ν g ε
    let E := (transitStorageConstant ν g+6*C^2)*(1/Real.sqrt a+δ+b*δ^2)+2*|trialIntercept ν g ε p-𝒢|
    |deriv (fun d => ∫ w,planeHeat g j T (microPath ν g ε d w) ∂μ) 0/((M:ℝ)^2*(T:ℝ))-𝒢|+
      |(∫ w,(planeHeat g j T (microPath ν g ε 0 w))^2 ∂μ)/(2*(M:ℝ)^2*(T:ℝ))-𝒢|≤ E :=
  (physical_two_slot_budget hν hg hε hε1 hn hp hδ hNp hNz 𝒢 ha s has hsb).2 j

/-! Theorem 2.1 (`th:main`) in the notation of the paper: `D=M²`, `t=ns`,
`J_t(Y)=∂_dE_dY(t)|_{d=0}/(Dt)` and `F_t(Y)=E_0Y(t)²/(2Dt)` for the bath heat `Q` and every
section `Y_j`, along any sequence with `a≤ M/n≤ b`, `ε≥0`, `nε²→ℓ>0`, uniformly over
`lo_n≤ s≤ exp((log n)^β)` with `lo_n→∞`; and `ℓG_ℓ→K>0` as `ℓ→∞`. No hypothesis from
Proposition 4.1 remains (`main_theorem`, MainTheorem.lean). -/
example {ℓ β : ℝ} (hl : 0<ℓ) (hβ0 : 0< β) (hβ : β<1/11)
    {m : ℕ → ℕ} [∀ n,NeZero (m n)] {ε : ℕ → ℝ} {a b : ℝ} (ha : 0< a)
    (hab : ∀ n : ℕ,0< n → a*(n:ℝ) ≤ m n ∧ (m n:ℝ) ≤ b*n) (hε : ∀ n,0 ≤ ε n)
    (scale : Filter.Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) Filter.atTop (nhds ℓ))
    {lo : ℕ → ℝ} (hlo : Filter.Tendsto lo Filter.atTop Filter.atTop) :
    let 𝒢 := zeroWidth (one_pos : (0:ℝ)<1) ℓ
    let K := oddConductivity (one_pos : (0:ℝ)<1)
    0<𝒢 ∧ (∀ η>0,∀ᶠ n in Filter.atTop,∀ s : ℝ≥0,lo n ≤ (s:ℝ) → (s:ℝ) ≤ Real.exp (Real.log n^β) →
      let t : ℝ≥0 := n*s
      let μ := preparedLaw n (m n) 1 1 (ε n)
      let D := (m n:ℝ)^2
      (|deriv (fun d => ∫ z,recordQ 1 1 (ε n) t (microPath 1 1 (ε n) d z) ∂μ) 0/(D*t)-𝒢|+
        |(∫ z,(recordQ 1 1 (ε n) t (microPath 1 1 (ε n) 0 z))^2 ∂μ)/(2*D*t)-𝒢| ≤ η) ∧
      ∀ j : Fin n,
        |deriv (fun d => ∫ z,planeHeat 1 j t (microPath 1 1 (ε n) d z) ∂μ) 0/(D*t)-𝒢|+
          |(∫ z,(planeHeat 1 j t (microPath 1 1 (ε n) 0 z))^2 ∂μ)/(2*D*t)-𝒢| ≤ η) ∧
    Filter.Tendsto (fun ℓ' => ℓ'*zeroWidth (one_pos : (0:ℝ)<1) ℓ') Filter.atTop (nhds K) ∧ 0<K := by
  intro 𝒢 K
  exact main_theorem hl hβ0 hβ ha hab hε scale hlo

/-! Corollary 2.3 (`cor:measurement`) in the notation of the paper: at `t_n=n log n`, with `D=M²`,
the response conductivity `ε²n·∂_dE_dY(t_n)|_{d=0}/(Dt_n)` and the fluctuation conductivity
`ε²n·E_0Y(t_n)²/(2Dt_n)` of the bath heat and of every section converge to `ℓG_ℓ(0)`, uniformly
over the section, and `ℓG_ℓ(0)→K>0` as `ℓ→∞` (`measurement_corollary`, MainTheorem.lean). -/
example {ℓ : ℝ} (hl : 0<ℓ)
    {m : ℕ → ℕ} [∀ n,NeZero (m n)] {ε : ℕ → ℝ} {a b : ℝ} (ha : 0< a)
    (hab : ∀ n : ℕ,0< n → a*(n:ℝ) ≤ m n ∧ (m n:ℝ) ≤ b*n) (hε : ∀ n,0 ≤ ε n)
    (scale : Filter.Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) Filter.atTop (nhds ℓ)) :
    let L := ℓ*zeroWidth (one_pos : (0:ℝ)<1) ℓ
    let K := oddConductivity (one_pos : (0:ℝ)<1)
    (∀ η>0,∀ᶠ n : ℕ in Filter.atTop,
      let t : ℝ≥0 := n*(Real.log n).toNNReal
      let μ := preparedLaw n (m n) 1 1 (ε n)
      let D := (m n:ℝ)^2
      (|(n:ℝ)*ε n^2*(deriv (fun d => ∫ z,recordQ 1 1 (ε n) t (microPath 1 1 (ε n) d z) ∂μ) 0/(D*t))-L| ≤ η ∧
        |(n:ℝ)*ε n^2*((∫ z,(recordQ 1 1 (ε n) t (microPath 1 1 (ε n) 0 z))^2 ∂μ)/(2*D*t))-L| ≤ η) ∧
      ∀ j : Fin n,
        |(n:ℝ)*ε n^2*(deriv (fun d => ∫ z,planeHeat 1 j t (microPath 1 1 (ε n) d z) ∂μ) 0/(D*t))-L| ≤ η ∧
          |(n:ℝ)*ε n^2*((∫ z,(planeHeat 1 j t (microPath 1 1 (ε n) 0 z))^2 ∂μ)/(2*D*t))-L| ≤ η) ∧
    Filter.Tendsto (fun ℓ' => ℓ'*zeroWidth (one_pos : (0:ℝ)<1) ℓ') Filter.atTop (nhds K) ∧ 0<K := by
  intro L K
  exact measurement_corollary hl ha hab hε scale

/-- `K=⟨v,A_-^{-1}v⟩` (R27 (254)): the normal velocity paired with the inverse of the odd part of
the collision operator applied to it. -/
example : oddConductivity (one_pos : (0:ℝ)<1)=
    inner ℝ (liftR (velW one_pos)) (oddResolvent one_pos 0 (liftR (velW one_pos))) :=
  odd_conductivity_lift one_pos
