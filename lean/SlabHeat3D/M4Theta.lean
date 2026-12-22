import SlabHeat3D.M4Concrete
import SlabHeat3D.PolynomialAdjoint

/-!
# M4: momentum reversal `Θ` on the Gibbs space and on `V_{d_*}`

growing.tex, le:gr-weak: "after applying `Θ`, which preserves the degrees and the
three-leg readings and satisfies `L^*Θ=ΘL`", and "The same holds for `Θx`".
technical.tex: `𝒦^*=Θ𝒦Θ`.

`Θf=f∘Θ` is a measure-preserving composition, hence an isometry of `L²(γ)`;
it is self-adjoint and an involution, preserves every polynomial space, hence
commutes with every orthogonal projection onto them and with the grades of
`V_{d_*}`. On `V_{d_*}` the cut `𝒦` satisfies `𝒦_V^*=Θ𝒦_VΘ`
(`kgV_adjoint_theta`), from the pairing identity on the smooth core
`physical_transit_core_adjoint`.
-/

namespace SlabHeat3D
open MeasureTheory Function FiniteMin
open scoped InnerProductSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- A self-adjoint map that preserves a closed subspace commutes with its
orthogonal projection. -/
theorem starProjection_comm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Submodule ℝ E) [K.HasOrthogonalProjection] (T : E →L[ℝ] E)
    (hT : ∀ x y,⟪T x,y⟫_ℝ=⟪x,T y⟫_ℝ) (hK : ∀ x ∈ K,T x ∈ K) (x : E) :
    K.starProjection (T x)=T (K.starProjection x) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (hK _ (K.starProjection_apply_mem x)) ?_
  intro w hw
  rw [← map_sub,hT]
  exact Submodule.inner_left_of_mem_orthogonal (hK w hw) (K.sub_starProjection_mem_orthogonal x)

variable {n M : ℕ} [NeZero M] {ν g ε : ℝ}
local notation "Ph" => Phase n M
local notation "Pol" => ParityPolynomial (Phase n M)
local notation "G" => gibbs n M ν g ε
local notation "H" => Lp ℝ 2 (gibbs n M ν g ε)
local notation "Θ" => momentumReverse (n:=n) (M:=M)

variable (ν g ε) in
/-- `Θf=f∘Θ` on `L²(γ)`. -/
def thetaH : H →ₗᵢ[ℝ] H :=
  Lp.compMeasurePreservingₗᵢ ℝ Θ (momentumReverse_gibbs ν g ε)

theorem momentumReverse_invol : Involutive Θ := by intro x; simp [momentumReverse]

theorem thetaH_coe (f : H) : (thetaH ν g ε f : Ph → ℝ) =ᵐ[G] (f : Ph → ℝ) ∘ Θ :=
  Lp.coeFn_compMeasurePreserving f (momentumReverse_gibbs ν g ε)

theorem thetaH_twice (f : H) : thetaH ν g ε (thetaH ν g ε f)=f := by
  apply Lp.ext
  have h1 := thetaH_coe (ν:=ν) (g:=g) (ε:=ε) (thetaH ν g ε f)
  have h2 := (momentumReverse_gibbs (n:=n) (M:=M) ν g ε).quasiMeasurePreserving.ae
    (thetaH_coe (ν:=ν) (g:=g) (ε:=ε) f)
  filter_upwards [h1,h2] with x a b
  rw [a,comp_apply,b,comp_apply,momentumReverse_invol]

theorem thetaH_inner (f f' : H) : ⟪thetaH ν g ε f,f'⟫_ℝ=⟪f,thetaH ν g ε f'⟫_ℝ := by
  conv_lhs => rw [← thetaH_twice (ν:=ν) (g:=g) (ε:=ε) f']
  exact LinearIsometry.inner_map_map _ _ _

theorem thetaH_toLp {f : Ph → ℝ} (hf : MemLp f 2 G) :
    thetaH ν g ε (hf.toLp f)=(hf.comp_measurePreserving (momentumReverse_gibbs ν g ε)).toLp (f ∘ Θ) :=
  Lp.toLp_compMeasurePreserving hf _

theorem momentumReversalLinear_coe : ⇑(momentumReversalLinear n M)=Θ := by
  funext x; rfl

variable (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
local notation "PS" => gibbsPolynomialSpace (n:=n) (M:=M) hν hg hε

theorem thetaH_mem {d : ℕ} {f : H} (hf : f ∈ PS d) : thetaH ν g ε f ∈ PS d := by
  obtain ⟨⟨a,ha⟩,rfl⟩ := hf
  have ha' : Pol d (a ∘ Θ) := by
    have := ha.comp_linear (momentumReversalLinear n M)
    rwa [momentumReversalLinear_coe] at this
  refine ⟨⟨a ∘ Θ,ha'⟩,?_⟩
  change (physical_trial_L2 hν hg hε ha'.temperate).toLp (a ∘ Θ)=
    thetaH ν g ε ((physical_trial_L2 hν hg hε (show Pol d a from ha).temperate).toLp a)
  rw [thetaH_toLp]

theorem thetaH_proj (d : ℕ) (f : H) :
    (PS d).starProjection (thetaH ν g ε f)=thetaH ν g ε ((PS d).starProjection f) :=
  starProjection_comm (PS d) (thetaH ν g ε).toContinuousLinearMap thetaH_inner
    (fun _ h => thetaH_mem hν hg hε h) f

/-! ### On `V_D` -/

variable (D : ℕ)

/-- `Θ` on `V_D`. -/
def thetaV : PS D →L[ℝ] PS D :=
  restrictV _ (thetaH ν g ε).toContinuousLinearMap fun _ h => thetaH_mem hν hg hε h

local notation "TV" => thetaV (n:=n) (M:=M) hν hg hε

@[simp] theorem thetaV_coe (x : PS D) : (TV D x : H)=thetaH ν g ε x := rfl

theorem thetaV_twice (x : PS D) : TV D (TV D x)=x :=
  Subtype.ext (thetaH_twice _)

theorem thetaV_inner (x y : PS D) : ⟪TV D x,y⟫_ℝ=⟪x,TV D y⟫_ℝ := by
  simp only [Submodule.coe_inner,thetaV_coe]
  exact thetaH_inner _ _

theorem thetaV_norm (x : PS D) : ‖TV D x‖=‖x‖ := by
  change ‖thetaH ν g ε (x : H)‖=‖(x : H)‖
  exact LinearIsometry.norm_map _ _

theorem thetaV_adjoint : ContinuousLinearMap.adjoint (TV D)=TV D := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  exact thetaV_inner hν hg hε D

/-- `Θ` commutes with the grades `Π_{2i}` of `V_{2(m+1)}`. -/
theorem thetaV_grV (m : ℕ) (i : Fin (m+2)) (x : PS (2*(m+1))) :
    grV hν hg hε m i (TV _ x)=TV _ (grV hν hg hε m i x) := by
  have hQ : ∀ j,(chainQ (degChain hν hg hε (2*(m+1))) j) (TV _ x)=TV _ (chainQ (degChain hν hg hε (2*(m+1))) j x) := by
    intro j
    refine starProjection_comm _ (TV _) (thetaV_inner hν hg hε _) ?_ x
    intro z hz
    unfold degChain at hz ⊢
    split_ifs at hz ⊢ with h0
    · rw [Submodule.mem_bot] at hz ⊢; rw [hz,map_zero]
    · exact thetaH_mem hν hg hε hz
  simp only [grV,chainP,ContinuousLinearMap.sub_apply,hQ,map_sub]

/-! ### `𝒦^*=Θ𝒦Θ` -/

/-- The pairing form of `𝒦^*=Θ𝒦Θ` on polynomials of degree `≤d`. -/
theorem gibbsK_reverse (hn : 0<n) {d : ℕ} (x z : PS d) :
    ⟪thetaH ν g ε ((gibbsK hν hg hε d ⟨thetaH ν g ε x,thetaH_mem hν hg hε x.2⟩ : PS (d+2)) : H),(z : H)⟫_ℝ=
      ⟪(x : H),(gibbsK hν hg hε d z : H)⟫_ℝ := by
  rcases x with ⟨_,⟨⟨a,ha⟩,rfl⟩⟩
  rcases z with ⟨_,⟨⟨f,hf⟩,rfl⟩⟩
  have ha0 : Pol d a := ha
  have hf0 : Pol d f := hf
  have ha' : Pol d (a ∘ Θ) := by
    have := ha0.comp_linear (momentumReversalLinear n M)
    rwa [momentumReversalLinear_coe] at this
  have ex : (⟨thetaH ν g ε (polynomialInGibbs hν hg hε d ⟨a,ha⟩),
      thetaH_mem hν hg hε ⟨⟨a,ha⟩,rfl⟩⟩ : PS d)=
      ⟨(physical_trial_L2 hν hg hε ha'.temperate).toLp (a ∘ Θ),⟨⟨a ∘ Θ,ha'⟩,rfl⟩⟩ := by
    apply Subtype.ext
    change thetaH ν g ε ((physical_trial_L2 hν hg hε ha0.temperate).toLp a)=_
    rw [thetaH_toLp]
  have ez : (⟨polynomialInGibbs hν hg hε d ⟨f,hf⟩,⟨⟨f,hf⟩,rfl⟩⟩ : PS d)=
      ⟨(physical_trial_L2 hν hg hε hf0.temperate).toLp f,⟨⟨f,hf0⟩,rfl⟩⟩ := rfl
  rw [ex,ez,gibbsK_apply hν hg hε ha',gibbsK_apply hν hg hε hf0,thetaH_toLp]
  have hK := (physical_transitK_degree ν g ε ha').temperate
  have hKr : HasTemperateGrowth (transitK ν g ε (a ∘ Θ) ∘ Θ) := hK.comp momentum_reverse_temperate
  change ⟪realTrial hν hg hε hKr,realTrial hν hg hε hf0.temperate⟫_ℝ=
    ⟪realTrial hν hg hε ha0.temperate,realTrial hν hg hε (physical_transitK_degree ν g ε hf0).temperate⟫_ℝ
  rw [real_trial_inner,real_trial_inner]
  have e := physical_transit_core_adjoint hν hg hε hn ha0.temperate hf0.temperate
  simp only [transitK,comp_apply] at e ⊢
  exact e.symm

/-- **`𝒦_V^*=Θ𝒦_VΘ`** on `V_{2D}`. -/
theorem kgV_adjoint_theta (hn : 0<n) (D : ℕ) :
    ContinuousLinearMap.adjoint (kgV hν hg hε D)=(TV (2*D)).comp ((kgV hν hg hε D).comp (TV (2*D))) := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x z
  simp only [ContinuousLinearMap.comp_apply]
  rw [thetaV_inner]
  simp only [Submodule.coe_inner,thetaV_coe,kgV,LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_comp,comp_apply,ContinuousLinearMap.coe_coe,Submodule.coe_subtype]
  have hA : ∀ u v : H,v ∈ PS (2*D) → ⟪((PS (2*D)).orthogonalProjection u : H),v⟫_ℝ=⟪u,v⟫_ℝ := by
    intro u v hv
    have e1 := Submodule.inner_starProjection_left_eq_right (PS (2*D)) u v
    rw [Submodule.starProjection_eq_self_iff.mpr hv] at e1
    exact e1
  rw [hA _ _ (thetaH_mem hν hg hε z.2),real_inner_comm _ (x : H),hA _ _ x.2,
    real_inner_comm (x : H),← thetaH_inner]
  exact gibbsK_reverse hν hg hε hn x z

end

end SlabHeat3D
