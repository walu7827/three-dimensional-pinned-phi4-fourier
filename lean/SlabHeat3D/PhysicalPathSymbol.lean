import SlabHeat3D.AngularSymbol
import SlabHeat3D.PathHolomorphy
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]

/-- The whole amplitude in (34), including the frequency weight. -/
def shiftedAmplitude (V : ℕ → ℂ) (m s : ℝ) (u : ThreeAngles)
    (i j : Fin (n+1)) (p : ℕ) (a c : Bool) (h : ThreeAngles) :=
  let w := shiftedEnergy m u h
  pathAmplitude V (signedBath s w) (shiftedRoot u h) i j p a c/(2*w)

def angleLine (v : ThreeAngles) (z : ℂ) : ThreeAngles := (z*v.1,z*v.2.1,z*v.2.2)

theorem angle_line_norm {v : ThreeAngles} (hv : ‖v‖≤1) (z : ℂ) : ‖angleLine v z‖≤‖z‖ := by
  change ‖z • v‖≤‖z‖
  rw [norm_smul]; exact mul_le_of_le_one_right (norm_nonneg _) hv

theorem differentiableAt_shifted_amplitude (V : ℕ → ℂ) (m s : ℝ) (u v : ThreeAngles)
    (i j : Fin (n+1)) (p : ℕ) (a c : Bool) (z : ℂ)
    (sp : shiftedEnergy m u (angleLine v z)∈slitPlane)
    (nz : shiftedRoot u (angleLine v z)≠0)
    (ha : frontA V (signedBath s (shiftedEnergy m u (angleLine v z)))
      (shiftedRoot u (angleLine v z)) (n/5+1)≠0) :
    DifferentiableAt ℂ (fun t => shiftedAmplitude V m s u i j p a c (angleLine v t)) z := by
  have wc : DifferentiableAt ℂ (fun t => shiftedEnergy m u (angleLine v t)) z := by
    simp only [shiftedEnergy,shiftedPair,angleLine]; fun_prop
  have qc : DifferentiableAt ℂ (fun t => shiftedRoot u (angleLine v t)) z := by
    simp only [shiftedRoot,angleLine]; fun_prop
  have bc : DifferentiableAt ℂ (fun t => signedBath s (shiftedEnergy m u (angleLine v t))) z :=
    (differentiableAt_const _).sub (((differentiableAt_const _).mul (wc.cpow_const sp)).mul (differentiableAt_const _))
  exact (differentiableAt_path V bc qc nz i j p a c ha).div ((differentiableAt_const _).mul wc)
    (mul_ne_zero two_ne_zero (slitPlane_ne_zero sp))

variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "hg" => (show (0:ℝ)≤1 by norm_num)

def physicalMassSq (n M : ℕ) [NeZero M] :=
  ν^2+3*ε*periodicHartreeValue hν hg hε n M hs

theorem physical_mass_range (n M : ℕ) [NeZero M] :
    physicalMassSq hν hε hs n M∈Set.Icc (ν^2) (2*ν^2) := by
  obtain ⟨a,b,_⟩ := physical_periodic_hartree_value hν hg hε n M hs
  unfold physicalMassSq
  have w := mul_le_mul_of_nonneg_left b (show 0≤3*ε by positivity)
  have g : 3*ε*(1/ν^2)≤ν^2 := by
    rw [←mul_div_assoc,mul_one]
    exact (div_le_iff₀ (by positivity : 0<ν^2)).mpr (by linarith only [hs])
  exact ⟨le_add_of_nonneg_right (by positivity),by linarith only [w,g]⟩

theorem sampled_path_amplitude (k : Face M) (θ s : ℝ) (i j : Fin (n+1)) (p : ℕ) (a c : Bool) :
    let ω := bandFrequency (slabBulkMass hν hε hs n M k) θ
    let V := cutMassContrast hν hε hs n M
    shiftedAmplitude V (physicalMassSq hν hε hs n M) s
      (anglePoint θ (transverseFrequency k.1) (transverseFrequency k.2)) i j p a c 0=
      pathAmplitude V (1-verticalPoint 0 (s*ω)) (upperRoot θ) i j p a c/(2*(ω:ℂ)^2) := by
  intro ω V
  have dp : 0<slabBulkMass hν hε hs n M k :=
    (sq_pos_of_pos hν).trans_le (physical_background_interval (n:=n) hν hε le_rfl hs k).1
  have op : 0<ω := band_frequency_pos dp θ
  have eq := shifted_physical_energy hν hε hs n M k θ
  change shiftedEnergy (physicalMassSq hν hε hs n M) _ 0=(ω:ℂ)^2 at eq
  simp only [shiftedAmplitude,eq,←Complex.ofReal_pow,signed_bath_real s (sq_pos_of_pos op),Real.sqrt_sq op.le]
  simp [shiftedRoot,anglePoint,upper_root_exp]

theorem sampled_path_sum (k : Face M) (i j : Fin (n+1)) (J : ℕ) (t θ s : ℝ) :
    let ω := bandFrequency (slabBulkMass hν hε hs n M k) θ
    let V := cutMassContrast hν hε hs n M
    pathAngularSum V i j J t θ ω (s*ω)=
      ∑ p ∈ range J, ∑ a : Bool, ∑ c : Bool,
        Complex.exp (I*((pathLength i j p a c:ℂ)*θ+((s*ω:ℝ):ℂ)*t))*
          shiftedAmplitude V (physicalMassSq hν hε hs n M) s
            (anglePoint θ (transverseFrequency k.1) (transverseFrequency k.2)) i j p a c 0 := by
  simp only [pathAngularSum,sampled_path_amplitude,mul_div_assoc]

end
end SlabHeat3D
