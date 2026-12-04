import SlabHeat3D.GibbsTemperate
import SlabHeat3D.PotentialWork
import SlabHeat3D.InitialHeat

namespace SlabHeat3D
open MeasureTheory
open scoped ContDiff BigOperators
noncomputable section
variable {n M : ℕ} [NeZero M]
private abbrev dir (v : Phase n M) (a : Phase n M → ℝ) (x : Phase n M) := fderiv ℝ a x v

private theorem smooth_dir {a : Phase n M → ℝ} (ha : ContDiff ℝ ∞ a) (v : Phase n M) :
    ContDiff ℝ ∞ (dir v a) := (ha.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const

private theorem dir_mul {a f : Phase n M → ℝ} (ha : ContDiff ℝ ∞ a) (hf : ContDiff ℝ ∞ f)
    (v x : Phase n M) :
    dir v (fun y => a y*f y) x=a x*dir v f x+f x*dir v a x := by
  change fderiv ℝ _ x v=_
  rw [fderiv_fun_mul (ha.differentiable (by simp) x) (hf.differentiable (by simp) x)]
  rfl

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
include hν hg hε
local notation "G" => gibbs n M ν g ε

/-- Integration along a fixed phase direction in the interacting Gibbs law.
Both observables can grow polynomially at infinity. -/
theorem gibbs_direction_ibp (v : Phase n M) {a f : Phase n M → ℝ}
    (hta : Function.HasTemperateGrowth a) (htf : Function.HasTemperateGrowth f) :
    (∫ x,a x*fderiv ℝ f x v ∂G) =
      ∫ x,(a x*fderiv ℝ (energy ν g ε) x v-fderiv ℝ a x v)*f x ∂G := by
  have ha := hta.1
  have hf := htf.1
  let H := energy (n:=n) (M:=M) ν g ε
  let w := fun x : Phase n M => Real.exp (-H x)
  let A := fun x => w x*a x
  have hH := smooth_energy (n:=n) (M:=M) ν g ε
  have hw : ContDiff ℝ ∞ w := hH.neg.exp
  have hA := hw.mul ha
  have dw (x) : dir v w x= -w x*dir v H x := by
    change fderiv ℝ (fun y => Real.exp (-H y)) x v=_
    have hn : DifferentiableAt ℝ (fun y => -H y) x := (hH.differentiable (by simp) x).neg
    rw [fderiv_exp hn,fderiv_fun_neg]
    change Real.exp (-H x)*(-dir v H x)= -Real.exp (-H x)*dir v H x
    ring
  letI : (volume : Measure (Field n M)).IsAddHaarMeasure := isAddHaarMeasure_volume_pi _
  letI : (volume : Measure (Phase n M)).IsAddHaarMeasure := by
    change ((volume : Measure (Field n M)).prod volume).IsAddHaarMeasure; infer_instance
  have e : (∫ x,A x*dir v f x)= -∫ x,dir v A x*f x := by
    apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    · have hu := (physical_temperate_integrable hν hg hε (((phase_direction_temperate hta v).sub
          (hta.mul (phase_direction_temperate (phase_energy_temperate ν g ε) v))).mul htf)).2
      apply hu.congr; apply ae_of_all; intro x
      change w x*((dir v a x-a x*dir v H x)*f x)=dir v (fun y => w y*a y) x*f x
      rw [dir_mul hw ha,dw]; ring
    · have hu := (physical_temperate_integrable hν hg hε (hta.mul (phase_direction_temperate htf v))).2
      apply hu.congr; apply ae_of_all; intro x
      change w x*(a x*dir v f x)=(w x*a x)*dir v f x; ring
    · have hu := (physical_temperate_integrable hν hg hε (hta.mul htf)).2
      apply hu.congr; apply ae_of_all; intro x
      change w x*(a x*f x)=(w x*a x)*f x; ring
    · exact fun x _ => hA.differentiable (by simp) x
    · exact fun x _ => hf.differentiable (by simp) x
  rw [gibbs_integral_eq hν hg hε,gibbs_integral_eq hν hg hε]
  congr 1
  change (∫ x,w x*(a x*dir v f x))=∫ x,w x*((a x*dir v H x-dir v a x)*f x)
  simp_rw [←mul_assoc (w _) (a _) (dir v f _)]
  rw [show (∫ x,w x*a x*dir v f x)=_ from e,←integral_neg]
  apply integral_congr_ae; filter_upwards with x
  dsimp only [A]; rw [dir_mul hw ha,dw]; ring

/-- A single physical Ornstein–Uhlenbeck port has the Gaussian gradient
form in the full interacting phase space. -/
theorem gibbs_reservoir_form (s : Site n M) {a f : Phase n M → ℝ}
    (hta : Function.HasTemperateGrowth a) (htf : Function.HasTemperateGrowth f) :
    (∫ x,a x*reservoir 1 s f x ∂G)= -∫ x,momentumD s a x*momentumD s f x ∂G := by
  letI := gibbs_probability (n:=n) (M:=M) hν hg hε
  let v := momentumDirection s
  have hb := phase_direction_temperate htf v
  have h := gibbs_direction_ibp hν hg hε v hta hb
  change (∫ x,a x*momentumD s (momentumD s f) x ∂G)=
    ∫ x,(a x*momentumD s (energy ν g ε) x-momentumD s a x)*momentumD s f x ∂G at h
  simp_rw [momentumD_energy,sub_mul] at h
  have hp : Continuous (fun x : Phase n M => x.2 s) := (continuous_apply s).comp continuous_snd
  have h1 : Integrable (fun x => a x*momentumD s (momentumD s f) x) G :=
    (physical_temperate_integrable hν hg hε (hta.mul (phase_direction_temperate hb v))).1
  have h2 : Integrable (fun x => a x*x.2 s*momentumD s f x) G :=
    (physical_temperate_integrable hν hg hε ((hta.mul (phase_momentum_temperate s)).mul hb)).1
  have h3 : Integrable (fun x => momentumD s a x*momentumD s f x) G :=
    (physical_temperate_integrable hν hg hε ((phase_direction_temperate hta v).mul hb)).1
  rw [integral_sub h2 h3] at h
  simp only [reservoir,one_mul,mul_sub,←mul_assoc]
  rw [integral_sub h1 h2,h]; ring

/-- The deterministic Hamiltonian drift integrates to zero in the
interacting Gibbs measure, including the quartic and both spatial ends. -/
theorem gibbs_hamilton_zero {f : Phase n M → ℝ} (htf : Function.HasTemperateGrowth f) :
    (∫ x,hamiltonDrift ν g ε f x ∂G)=0 := by
  let H := energy (n:=n) (M:=M) ν g ε
  letI := gibbs_probability (n:=n) (M:=M) hν hg hε
  let q := fun s : Site n M => ((Pi.single s 1,0) : Phase n M)
  let p := fun s : Site n M => momentumDirection (n:=n) (M:=M) s
  let a := fun s (x : Phase n M) => x.2 s
  let b := fun s => dir (q s) H
  have hA (s) : Function.HasTemperateGrowth (a s) := phase_momentum_temperate s
  have hB (s) : Function.HasTemperateGrowth (b s) := phase_direction_temperate (phase_energy_temperate ν g ε) (q s)
  have da (s) (x : Phase n M) : dir (q s) (a s) x=0 := by
    let L := (ContinuousLinearMap.proj (R:=ℝ) s).comp (ContinuousLinearMap.snd ℝ (Field n M) (Field n M))
    change fderiv ℝ L x (q s)=0
    rw [L.fderiv]; simp [L,q]
  have db (s) (x : Phase n M) : dir (p s) (b s) x=0 := by
    have h := deriv_momentum_slice (hB s).1 x.1 x.2 s (x.2 s)
    simp only [Function.update_eq_self,Prod.mk.eta] at h
    change momentumD s (b s) x=0
    rw [←h]
    have e : (fun u => b s (x.1,Function.update x.2 s u))=
        fun _ : ℝ => fderiv ℝ (potential ν g ε) x.1 (Pi.single s 1) := by
      funext u; exact position_energy_direction ν g ε x.1 _ _
    rw [e,deriv_const]
  let A := fun s x => a s x*dir (q s) f x
  let B := fun s x => b s x*dir (p s) f x
  have hiA (s) : Integrable (A s) G := (physical_temperate_integrable hν hg hε ((hA s).mul (phase_direction_temperate htf (q s)))).1
  have hiB (s) : Integrable (B s) G := (physical_temperate_integrable hν hg hε ((hB s).mul (phase_direction_temperate htf (p s)))).1
  have eq (s) : (∫ x,A s x ∂G)=∫ x,B s x ∂G := by
    have h1 := gibbs_direction_ibp hν hg hε (q s) (hA s) htf
    have h2 := gibbs_direction_ibp hν hg hε (p s) (hB s) htf
    change (∫ x,A s x ∂G)=∫ x,(a s x*b s x-dir (q s) (a s) x)*f x ∂G at h1
    change (∫ x,B s x ∂G)=∫ x,(b s x*momentumD s H x-dir (p s) (b s) x)*f x ∂G at h2
    rw [h1,h2]; apply integral_congr_ae; filter_upwards with x
    simp only [da,db,sub_zero,H,momentumD_energy,a]; ring
  change (∫ x,∑ s,(A s x-B s x) ∂G)=0
  have hi (s) : Integrable (fun x => A s x-B s x) G := (hiA s).sub (hiB s)
  rw [integral_finset_sum _ (fun i _ => hi i)]
  simp_rw [integral_sub (hiA _) (hiB _),eq,sub_self,Finset.sum_const_zero]

/-- The Gibbs pairing of f with its Hamiltonian evolution vanishes. -/
theorem gibbs_hamilton_energy_form {f : Phase n M → ℝ} (htf : Function.HasTemperateGrowth f) :
    (∫ x,f x*hamiltonDrift ν g ε f x ∂G)=0 := by
  have hf := htf.1
  have e := gibbs_hamilton_zero hν hg hε (htf.mul htf)
  have h (x : Phase n M) : hamiltonDrift ν g ε (fun y => f y*f y) x=2*(f x*hamiltonDrift ν g ε f x) := by
    unfold hamiltonDrift
    rw [←mul_assoc,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    unfold positionD momentumD
    change _*dir _ (fun y => f y*f y) x-_*dir _ (fun y => f y*f y) x=_
    rw [dir_mul hf hf,dir_mul hf hf]; dsimp only [dir]; ring
  change (∫ x,hamiltonDrift ν g ε (fun y => f y*f y) x ∂G)=0 at e
  simp only [h,integral_const_mul] at e
  linarith only [e]

/-- Dissipation of the authentic equilibrium slab generator on smooth tests
of temperate growth, including all polynomial tests, in transit-time units. Only the two physical faces enter. -/
theorem physical_transit_dirichlet_form {f : Phase n M → ℝ} (htf : Function.HasTemperateGrowth f) :
    (∫ x,f x*(-(n:ℝ)*generator ν g ε 0 f x) ∂G)=
      (n:ℝ)*((∑ a : Face M,∫ x,(momentumD (left a) f x)^2 ∂G)+
        ∑ a : Face M,∫ x,(momentumD (right a) f x)^2 ∂G) := by
  letI := gibbs_probability (n:=n) (M:=M) hν hg hε
  let D := fun s => momentumD (n:=n) (M:=M) s
  let R := fun s x => f x*reservoir 1 s f x
  let H := fun x => f x*hamiltonDrift ν g ε f x
  have hi (s) : Integrable (R s) G := by
    have hd := phase_direction_temperate htf (momentumDirection s)
    have HD : Function.HasTemperateGrowth (reservoir 1 s f) := by
      change Function.HasTemperateGrowth (fun x => 1*momentumD s (momentumD s f) x-x.2 s*momentumD s f x)
      simp only [one_mul]
      exact (phase_direction_temperate hd (momentumDirection s)).sub ((phase_momentum_temperate s).mul hd)
    exact (physical_temperate_integrable hν hg hε (htf.mul HD)).1
  have hH : Integrable H G := by
    have hh : Function.HasTemperateGrowth (hamiltonDrift ν g ε f) := by
      apply Function.HasTemperateGrowth.sum; intro i _
      exact ((phase_momentum_temperate i).mul (phase_direction_temperate htf (Pi.single i 1,0))).sub
        ((phase_direction_temperate (phase_energy_temperate ν g ε) (Pi.single i 1,0)).mul (phase_direction_temperate htf (momentumDirection i)))
    exact (physical_temperate_integrable hν hg hε (htf.mul hh)).1
  have eq (s) : (∫ x,R s x ∂G)= -(∫ x,(D s f x)^2 ∂G) := by
    simpa only [D,R,sq] using gibbs_reservoir_form hν hg hε s htf htf
  have point (x) : f x*(-(n:ℝ)*generator ν g ε 0 f x)=
      -(n:ℝ)*(H x+(∑ a : Face M,R (left a) x)+∑ a : Face M,R (right a) x) := by
    rw [show f x*(-(n:ℝ)*generator ν g ε 0 f x)= -(n:ℝ)*(f x*generator ν g ε 0 f x) by ring]
    congr 1
    simp only [H,R,generator,zero_div,add_zero,sub_zero,mul_add,Finset.mul_sum]
  have hil : Integrable (fun x => ∑ i : Face M,R (left i) x) G := integrable_finset_sum _ fun i _ => hi (left i)
  have hir : Integrable (fun x => ∑ i : Face M,R (right i) x) G := integrable_finset_sum _ fun i _ => hi (right i)
  have hhl : Integrable (fun x => H x+∑ i : Face M,R (left i) x) G := hH.add hil
  simp_rw [point]; rw [integral_const_mul,integral_add hhl hir,integral_add hH hil,
    integral_finset_sum _ (fun i _ => hi (left i)), integral_finset_sum _ (fun i _ => hi (right i))]
  have hz : (∫ x,H x ∂G)=0 := gibbs_hamilton_energy_form hν hg hε htf
  simp only [hz,eq,zero_add,Finset.sum_neg_distrib,D]; ring

end
end SlabHeat3D
