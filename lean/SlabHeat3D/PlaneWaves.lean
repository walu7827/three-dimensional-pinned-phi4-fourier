import SlabHeat3D.PathContinuity
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

variable {n : ℕ}

def angleEnergy (m : ℝ) (θ x y : ℂ) :=
  (m:ℂ)+6-2*Complex.cos θ-2*Complex.cos x-2*Complex.cos y

def regularWave (V : ℕ → ℂ) (n : ℕ) (m s : ℝ) (θ x y : ℂ) : Prop :=
  let w := angleEnergy m θ x y
  w∈slitPlane ∧ frontA V (signedBath s w) (Complex.exp (θ*I)) (n/5+1)≠0

def planeWave (V : ℕ → ℂ) (m s t : ℝ) (i j : Fin (n+1)) (p : ℕ) (a c : Bool) (θ x y : ℂ) :=
  let w := angleEnergy m θ x y
  Complex.exp (I*((pathLength i j p a c:ℂ)*θ+(s:ℂ)*w^((1:ℂ)/2)*t))*
    angularAmplitude V m s i j p a c θ x y

theorem plane_wave_periods (V : ℕ → ℂ) (m s t : ℝ) (i j : Fin (n+1)) (p : ℕ) (a c : Bool) :
    let f := planeWave V m s t i j p a c
    ∀ θ x y,f θ (x+2*π) y=f θ x y ∧ f θ x (y+2*π)=f θ x y := by
  intro f θ x y
  obtain ⟨_,u,v⟩ := angular_amplitude_periods V m s i j p a c θ x y
  simp only [f,planeWave,angleEnergy,Complex.cos_add_two_pi,u,v,and_self]

theorem continuousAt_plane_wave {X : Type*} [TopologicalSpace X] {θ x y : X → ℂ} {z : X}
    (ht : ContinuousAt θ z) (hx : ContinuousAt x z) (hy : ContinuousAt y z)
    (V : ℕ → ℂ) (m s t : ℝ) (i j : Fin (n+1)) (p : ℕ) (a c : Bool)
    (h : regularWave V n m s (θ z) (x z) (y z)) :
    ContinuousAt (fun u => planeWave V m s t i j p a c (θ u) (x u) (y u)) z := by
  let w := fun u => angleEnergy m (θ u) (x u) (y u)
  have wc : ContinuousAt w z := by unfold w angleEnergy; fun_prop
  have cp : ContinuousAt (fun v : ℂ => v^((1:ℂ)/2)) (w z) :=
    (differentiableAt_id.cpow_const h.1).continuousAt
  have root := cp.comp wc
  have bc : ContinuousAt (fun u => signedBath s (w u)) z :=
    continuousAt_const.sub ((continuousAt_const.mul root).mul continuousAt_const)
  have qc : ContinuousAt (fun u => Complex.exp (θ u*I)) z := by fun_prop
  have amp := (continuousAt_path V bc qc (Complex.exp_ne_zero _) i j p a c h.2).div
    (continuousAt_const.mul wc) (mul_ne_zero two_ne_zero (slitPlane_ne_zero h.1))
  exact (continuousAt_const.mul ((continuousAt_const.mul ht).add
    ((continuousAt_const.mul root).mul continuousAt_const))).cexp.mul amp

theorem differentiableAt_plane_wave {x y : ℂ → ℂ} {z : ℂ}
    (hx : DifferentiableAt ℂ x z) (hy : DifferentiableAt ℂ y z)
    (V : ℕ → ℂ) (m s t : ℝ) (i j : Fin (n+1)) (p : ℕ) (a c : Bool) (θ : ℂ)
    (h : regularWave V n m s θ (x z) (y z)) :
    DifferentiableAt ℂ (fun u => planeWave V m s t i j p a c θ (x u) (y u)) z := by
  let w := fun u => angleEnergy m θ (x u) (y u)
  have wc : DifferentiableAt ℂ w z := by unfold w angleEnergy; fun_prop
  have root := wc.cpow_const (c:=(1:ℂ)/2) h.1
  have bc : DifferentiableAt ℂ (fun u => signedBath s (w u)) z :=
    (differentiableAt_const _).sub (((differentiableAt_const _).mul root).mul (differentiableAt_const _))
  have amp := (differentiableAt_path V bc (differentiableAt_const (Complex.exp (θ*I)))
    (Complex.exp_ne_zero _) i j p a c h.2).div ((differentiableAt_const _).mul wc)
      (mul_ne_zero two_ne_zero (slitPlane_ne_zero h.1))
  exact ((differentiableAt_const I).mul ((differentiableAt_const _).add
    (((differentiableAt_const (s:ℂ)).mul root).mul (differentiableAt_const (t:ℂ))))).cexp.mul amp

theorem sampled_plane_wave {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
    {M : ℕ} [NeZero M] (k : Face M) (i j : Fin (n+1)) (J : ℕ) (t θ s : ℝ) :
    angularPathSum hν hε hs k i j J t θ s=
      ∑ p ∈ range J, ∑ a : Bool, ∑ c : Bool,
        planeWave (cutMassContrast hν hε hs n M) (physicalMassSq hν hε hs n M) s t i j p a c θ
          (transverseFrequency k.1) (transverseFrequency k.2) := by
  let ω := bandFrequency (slabBulkMass hν hε hs n M k) θ
  have dp : 0<slabBulkMass hν hε hs n M k :=
    (sq_pos_of_pos hν).trans_le (physical_background_interval (n:=n) hν hε le_rfl hs k).1
  have op : 0<ω := band_frequency_pos dp θ
  have e : angleEnergy (physicalMassSq hν hε hs n M) θ (transverseFrequency k.1) (transverseFrequency k.2)=(ω:ℂ)^2 := by
    have eq := shifted_physical_energy hν hε hs n M k θ
    simpa only [angleEnergy,physicalMassSq,shiftedEnergy,anglePoint,Prod.fst_zero,Prod.snd_zero,
      shifted_pair_cos,add_zero] using eq
  have w : ((ω:ℂ)^2)^((1:ℂ)/2)=(ω:ℂ) := by
    have h := Complex.ofReal_cpow (sq_nonneg ω) (1/2)
    rw [←Real.sqrt_eq_rpow,Real.sqrt_sq op.le] at h
    push_cast at h
    exact h.symm
  simp only [angularPathSum,planeWave,e,w,Complex.ofReal_mul,ω]

end
end SlabHeat3D
