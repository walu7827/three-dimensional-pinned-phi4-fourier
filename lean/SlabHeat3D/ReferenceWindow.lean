import SlabHeat3D.QuadraticWindow
import SlabHeat3D.ReferenceSimplex
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
open Matrix
open scoped Matrix MatrixOrder
variable {n : ℕ}
local notation "N" => Fin (n+1)
variable {M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "oneSpring" => (by norm_num : (0:ℝ)≤1)
local notation "Mat" => Matrix J J ℂ
local notation "RM" => Matrix J J ℝ
local notation "Root" => Matrix I I ℝ
local notation "V" => slabVolume n M
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν oneSpring he hs
local notation "K" => physicalHartree n M hν oneSpring he hs
local notation "Ph" => Phase n M
local notation "ρ" => referenceGibbs U
local notation "vH" => hartreeProfile n M hν oneSpring he hs
open ProbabilityTheory
local notation "Ω" => PreparedSample n M
local notation "μ" => Measure.prod ρ (bathLaw M)
local notation "TG" => Function.HasTemperateGrowth
local notation "D" => decodeEnergy U⁻¹

def quadraticWindow (W H : Root) (z a b : ℝ) :=
  (∫ t in a..b,(recordWeight z t:ℂ)*timeQuadratic W H t)/(area M:ℂ)

/-- R1 (4) in the original middle window. The second term is exactly
the signed quadratic contribution to be estimated by R5 (37)–(38). -/
theorem reference_window {a b z : ℝ} (ha : 0<a) (hab : a≤b) (hz : 0<z)
    (i : RecordIntegrable z a b (recordInner U K)) :
    middleReading z a b (referenceSimplex U vH)=
      (((n:ℝ)+1:ℝ):ℂ)*recordAverage z a b (recordInner U K)+quadraticWindow U K z a b := by
  have d : (area M:ℂ)≠0 := by
    have := NeZero.pos M
    have e : 0<area M := by unfold area; positivity
    exact_mod_cast e.ne'
  have j := quadratic_window_integrable (n:=n) (M:=M) hν he hs ha hab z
  rw [middle_reading_time hz]
  calc
    _ = ∫ t in a..b,((V:ℂ)*((recordWeight z t:ℂ)*frequencyMean (recordInner U K) t)+
        (recordWeight z t:ℂ)*timeQuadratic U K t)/(area M:ℂ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hab] at ht
      dsimp only
      rw [(reference_simplex_reading hν he hs (ha.trans_le ht.1)).2]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_div,intervalIntegral.integral_add (i.2.const_mul _) j,
        intervalIntegral.integral_const_mul,recordAverage,quadraticWindow,slabVolume]
      push_cast
      field_simp

/-- R5 (42) for the R1 middle-window observable, with precisely the
signed (37) contribution still displayed. No integrability or smallness
hypothesis is supplied by the caller. -/
theorem reference_window_error {ν δ b A ℓ : ℝ} (p : 0<ν) (hd : 0<δ)
    (hb : δ≤b) (ha : 0≤A) (hl : 0<ℓ) :
    ∃ C : ℝ,0<C ∧
    ∀ (ε : ℕ → ℝ) (m : ℕ → ℕ) [∀ n,NeZero (m n)] (he : ∀ n,0≤ε n),
      Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ) →
      (∀ᶠ n : ℕ in atTop,(n:ℝ)≤A*m n) →
      ∀ᶠ n : ℕ in atTop,∃ hs : 3*ε n<ν^4,∀ z T : ℝ,0<z → 1≤T → T≤δ*n →
        let W := hartreeEnergyRoot n (m n) p oneSpring (he n) hs
        let H := physicalHartree n (m n) p oneSpring (he n) hs
        let c := hartreeProfile n (m n) p oneSpring (he n) hs
        ‖((ε n:ℂ)^2)*(middleReading z (δ*n) (b*n) (referenceSimplex W c)-
            quadraticWindow W H z (δ*n) (b*n))-
          ((ε n^2*((n:ℝ)+1):ℝ):ℂ)*recordAverage z (δ*n) (b*n) (periodicInner ν W T)‖≤
          C*(T^(-(1/6):ℝ)+(T+T^2)*(ε n+Real.sqrt (1/((n:ℝ)+1)))+
            T/n*Real.log (2+n)) := by
  obtain ⟨C,hC,h⟩ := quartic_window_error p hd hb ha hl
  refine ⟨C,hC,?_⟩
  intro ε m inst he scale aspect
  filter_upwards [h ε m he scale aspect,eventually_gt_atTop (0:ℕ)] with n hn hn'
  obtain ⟨hs,g⟩ := hn
  refine ⟨hs,?_⟩
  intro z T hz hT ht W H c
  obtain ⟨i,_,e⟩ := g z T hz hT ht
  have np : 0<(n:ℝ) := by exact_mod_cast hn'
  dsimp only [W,H,c]
  rw [reference_window p (he n) hs (mul_pos hd np)
    (mul_le_mul_of_nonneg_right hb np.le) hz i,add_sub_cancel_right]
  push_cast at e ⊢
  rw [←mul_assoc]
  exact e

end
end SlabHeat3D
