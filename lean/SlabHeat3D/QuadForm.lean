import SlabHeat3D.GibbsGreen
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # M3, Lemma quad-form of the paper (Appendix "Inputs to the stability")

For tests `u,v` on the original slab, with `T=-L` the negative of the
actual zero-bias generator and `μ` the interacting Gibbs law,
`⟨u,Tv⟩ = μ[∂_q u·∂_p v - ∂_p u·∂_q v + ∂u·∂v]`,
where `∂` is the momentum gradient on the two physical faces.

The paper proves this by integration by parts in `μ`; the second
derivatives cancel in the antisymmetric combination. Here the identity is
proved for all smooth tests of temperate growth, which include the
quadratic polynomials of the lemma: the mixed second derivatives cancel by
symmetry of the second derivative, not only because they are constants.

The second assertion of the lemma, that for quadratic `u,v` the right side
depends only on the covariance of `μ` (and hence equals the Gaussian form
with stiffness `H`), is not yet formalized here.
-/

namespace SlabHeat3D
open MeasureTheory
open scoped ContDiff
noncomputable section
variable {n M : ℕ} [NeZero M]

/-- Mixed directional derivatives of a smooth test commute. -/
theorem mixed_direction_symm {v : Phase n M → ℝ} (hv : ContDiff ℝ ∞ v) (a b x : Phase n M) :
    fderiv ℝ (fun y => fderiv ℝ v y a) x b=fderiv ℝ (fun y => fderiv ℝ v y b) x a := by
  have h2 : ContDiffAt ℝ 2 v x := (hv.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
  have hs : IsSymmSndFDerivAt ℝ v x := h2.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
  have hd : Differentiable ℝ (fderiv ℝ v) :=
    (hv.fderiv_right (m:=∞) (by simp)).differentiable (by simp)
  have e (w : Phase n M) :
      fderiv ℝ (fun y => fderiv ℝ v y w) x=fun z => fderiv ℝ (fderiv ℝ v) x z w := by
    have h := fderiv_clm_apply (c:=fderiv ℝ v) (u:=fun _ : Phase n M => w) (hd x) (differentiableAt_const w)
    rw [h]; ext z; simp
  rw [e a,e b]
  exact hs b a

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
include hν hg hε
local notation "G" => gibbs n M ν g ε

/-- One site of the Hamiltonian part of Lemma quad-form. -/
theorem gibbs_hamilton_site_pair (s : Site n M) {u v : Phase n M → ℝ}
    (hu : Function.HasTemperateGrowth u) (hv : Function.HasTemperateGrowth v) :
    (∫ x,u x*(x.2 s*positionD s v x-
        positionD s (fun y => hamiltonian ν g ε y.1 y.2) x*momentumD s v x) ∂G)=
      ∫ x,(momentumD s u x*positionD s v x-positionD s u x*momentumD s v x) ∂G := by
  let q : Phase n M := (Pi.single s 1,0)
  let p := momentumDirection (n:=n) (M:=M) s
  have tE := phase_energy_temperate (n:=n) (M:=M) ν g ε
  have tvq := phase_direction_temperate hv q
  have tvp := phase_direction_temperate hv p
  have tuq := phase_direction_temperate hu q
  have tup := phase_direction_temperate hu p
  have tEq := phase_direction_temperate tE q
  have tEp := phase_direction_temperate tE p
  have h1 := gibbs_direction_ibp hν hg hε p hu tvq
  have h2 := gibbs_direction_ibp hν hg hε q hu tvp
  have sym (x : Phase n M) : fderiv ℝ (fun y => fderiv ℝ v y q) x p=fderiv ℝ (fun y => fderiv ℝ v y p) x q :=
    mixed_direction_symm hv.1 q p x
  simp_rw [sym] at h1
  rw [h1] at h2
  have int (f : Phase n M → ℝ) (hf : Function.HasTemperateGrowth f) : Integrable f G :=
    (physical_temperate_integrable hν hg hε hf).1
  have i1 : Integrable (fun x => (u x*fderiv ℝ (energy ν g ε) x p-fderiv ℝ u x p)*fderiv ℝ v x q) G :=
    int _ (((hu.mul tEp).sub tup).mul tvq)
  have i2 : Integrable (fun x => (u x*fderiv ℝ (energy ν g ε) x q-fderiv ℝ u x q)*fderiv ℝ v x p) G :=
    int _ (((hu.mul tEq).sub tuq).mul tvp)
  have iR : Integrable (fun x => fderiv ℝ u x p*fderiv ℝ v x q-fderiv ℝ u x q*fderiv ℝ v x p) G :=
    int _ ((tup.mul tvq).sub (tuq.mul tvp))
  have pt (x : Phase n M) :
      u x*(x.2 s*fderiv ℝ v x q-fderiv ℝ (energy ν g ε) x q*fderiv ℝ v x p)=
        (fderiv ℝ u x p*fderiv ℝ v x q-fderiv ℝ u x q*fderiv ℝ v x p)+
          ((u x*fderiv ℝ (energy ν g ε) x p-fderiv ℝ u x p)*fderiv ℝ v x q-
            (u x*fderiv ℝ (energy ν g ε) x q-fderiv ℝ u x q)*fderiv ℝ v x p) := by
    have e : fderiv ℝ (energy ν g ε) x p=x.2 s := momentumD_energy ν g ε s x
    rw [e]; ring
  change (∫ x,u x*(x.2 s*fderiv ℝ v x q-fderiv ℝ (energy ν g ε) x q*fderiv ℝ v x p) ∂G)=
    ∫ x,(fderiv ℝ u x p*fderiv ℝ v x q-fderiv ℝ u x q*fderiv ℝ v x p) ∂G
  simp_rw [pt]
  rw [integral_add (f:=fun x => fderiv ℝ u x p*fderiv ℝ v x q-fderiv ℝ u x q*fderiv ℝ v x p)
    (g:=fun x => (u x*fderiv ℝ (energy ν g ε) x p-fderiv ℝ u x p)*fderiv ℝ v x q-
      (u x*fderiv ℝ (energy ν g ε) x q-fderiv ℝ u x q)*fderiv ℝ v x p) iR (i1.sub i2),
    integral_sub i1 i2,h2,sub_self,add_zero]

/-- The Hamiltonian part of Lemma quad-form, summed over all sites. -/
theorem gibbs_hamilton_pair {u v : Phase n M → ℝ}
    (hu : Function.HasTemperateGrowth u) (hv : Function.HasTemperateGrowth v) :
    (∫ x,u x*hamiltonDrift ν g ε v x ∂G)=
      ∑ s,∫ x,(momentumD s u x*positionD s v x-positionD s u x*momentumD s v x) ∂G := by
  have tE := phase_energy_temperate (n:=n) (M:=M) ν g ε
  have hi (s : Site n M) : Integrable (fun x => u x*(x.2 s*positionD s v x-
      positionD s (fun y => hamiltonian ν g ε y.1 y.2) x*momentumD s v x)) G :=
    (physical_temperate_integrable hν hg hε (hu.mul (((phase_momentum_temperate s).mul
      (phase_direction_temperate hv _)).sub ((phase_direction_temperate tE _).mul
        (phase_direction_temperate hv _))))).1
  have e (x : Phase n M) : u x*hamiltonDrift ν g ε v x=∑ s,u x*(x.2 s*positionD s v x-
      positionD s (fun y => hamiltonian ν g ε y.1 y.2) x*momentumD s v x) := by
    rw [hamiltonDrift,Finset.mul_sum]
  simp_rw [e]
  rw [integral_finset_sum _ (fun s _ => hi s)]
  exact Finset.sum_congr rfl fun s _ => gibbs_hamilton_site_pair hν hg hε s hu hv

/-- **Lemma quad-form**, first assertion, for the actual zero-bias
generator: `⟨u,Tv⟩=μ[∂_q u·∂_p v-∂_p u·∂_q v+∂u·∂v]` with `T=-L`. -/
theorem physical_quad_form {u v : Phase n M → ℝ}
    (hu : Function.HasTemperateGrowth u) (hv : Function.HasTemperateGrowth v) :
    (∫ x,u x*(-generator ν g ε 0 v x) ∂G)=
      (∑ s,∫ x,(positionD s u x*momentumD s v x-momentumD s u x*positionD s v x) ∂G)+
        ((∑ a : Face M,∫ x,momentumD (left a) u x*momentumD (left a) v x ∂G)+
          ∑ a : Face M,∫ x,momentumD (right a) u x*momentumD (right a) v x ∂G) := by
  letI := gibbs_probability (n:=n) (M:=M) hν hg hε
  let R := fun s x => u x*reservoir 1 s v x
  let H := fun x => u x*hamiltonDrift ν g ε v x
  have hi (s) : Integrable (R s) G := by
    have hd := phase_direction_temperate hv (momentumDirection s)
    have HD : Function.HasTemperateGrowth (reservoir 1 s v) := by
      change Function.HasTemperateGrowth (fun x => 1*momentumD s (momentumD s v) x-x.2 s*momentumD s v x)
      simp only [one_mul]
      exact (phase_direction_temperate hd (momentumDirection s)).sub ((phase_momentum_temperate s).mul hd)
    exact (physical_temperate_integrable hν hg hε (hu.mul HD)).1
  have hH : Integrable H G := by
    have hh : Function.HasTemperateGrowth (hamiltonDrift ν g ε v) := by
      apply Function.HasTemperateGrowth.sum; intro i _
      exact ((phase_momentum_temperate i).mul (phase_direction_temperate hv (Pi.single i 1,0))).sub
        ((phase_direction_temperate (phase_energy_temperate ν g ε) (Pi.single i 1,0)).mul
          (phase_direction_temperate hv (momentumDirection i)))
    exact (physical_temperate_integrable hν hg hε (hu.mul hh)).1
  have eq (s) : (∫ x,R s x ∂G)= -∫ x,momentumD s u x*momentumD s v x ∂G :=
    gibbs_reservoir_form hν hg hε s hu hv
  have point (x) : u x*(-generator ν g ε 0 v x)=
      -(H x+(∑ a : Face M,R (left a) x)+∑ a : Face M,R (right a) x) := by
    rw [show u x*(-generator ν g ε 0 v x)= -(u x*generator ν g ε 0 v x) by ring]
    congr 1
    simp only [H,R,generator,zero_div,add_zero,sub_zero,mul_add,Finset.mul_sum]
  have hil : Integrable (fun x => ∑ i : Face M,R (left i) x) G := integrable_finset_sum _ fun i _ => hi (left i)
  have hir : Integrable (fun x => ∑ i : Face M,R (right i) x) G := integrable_finset_sum _ fun i _ => hi (right i)
  have hhl : Integrable (fun x => H x+∑ i : Face M,R (left i) x) G := hH.add hil
  have flip (s : Site n M) :
      (∫ x,(positionD s u x*momentumD s v x-momentumD s u x*positionD s v x) ∂G)=
        -∫ x,(momentumD s u x*positionD s v x-positionD s u x*momentumD s v x) ∂G := by
    rw [←integral_neg]; congr 1; funext x; ring
  simp_rw [point]
  rw [integral_neg,integral_add hhl hir,integral_add hH hil,
    integral_finset_sum _ (fun i _ => hi (left i)),integral_finset_sum _ (fun i _ => hi (right i))]
  have hz : (∫ x,H x ∂G)=∑ s,∫ x,(momentumD s u x*positionD s v x-positionD s u x*momentumD s v x) ∂G :=
    gibbs_hamilton_pair hν hg hε hu hv
  simp only [hz,eq,flip,Finset.sum_neg_distrib]
  ring

end
end SlabHeat3D
