import SlabHeat3D.WeightedFold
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
local notation "TG" => Function.HasTemperateGrowth
local notation "D" => decodeEnergy U⁻¹
local notation "qrow" => (fun i : I => energyTestRow U (siteTestRow i))
local notation "prow" => (fun i : I => (Pi.single (Sum.inr i) 1 : J → ℝ))

def quadraticCost (ν : ℝ) := (18/4)*((1+1/ν)^2)^2*(1/(2*ν^2))^2

/-- R5 (38) with the full duration integral, before substituting z=αε². -/
theorem quadratic_window_le {a b z : ℝ} (ha : 0<a) (hab : a≤b) (hz : 0<z) :
    ‖quadraticWindow U K z a b‖≤quadraticCost ν*z^2*((n:ℝ)+1)*b := by
  obtain ⟨i,g⟩ := fold_charge_mass (n:=n) (M:=M) hν he hs (ha.le.trans hab)
  let f := fun t => ∫ u in Set.Ioc 0 b,foldCharge U K t u
  have j : Integrable f volume := i.integral_prod_left
  have k := integral_mono_measure (Measure.restrict_le_self (s:=Set.Ioc a b))
    (ae_of_all _ (fun t => show 0≤f t from integral_nonneg fun u => fold_charge_nonneg U K t u)) j
  have e : ‖∫ t in Set.Ioc a b,(recordWeight z t:ℂ)*timeQuadratic U K t‖≤
      (18*z^2/4)*(∫ t in Set.Ioc a b,f t) := by
    rw [←integral_const_mul]
    apply norm_integral_le_of_norm_le (j.restrict.const_mul _)
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae i.prod_right_ae] with t ht it
    exact weighted_time_le hν he hs (ha.trans ht.1) ht.2 hz it
  have d : 0<area M := by
    have := NeZero.pos M
    unfold area
    positivity
  rw [quadraticWindow,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos d,
    intervalIntegral.integral_of_le hab]
  refine (div_le_div_of_nonneg_right (e.trans (mul_le_mul_of_nonneg_left
    (k.trans g) (by positivity))) d.le).trans_eq ?_
  unfold slabVolume quadraticCost
  field_simp


theorem quadratic_cost_nonneg (ν : ℝ) : 0≤quadraticCost ν := by
  unfold quadraticCost
  positivity

/-- R5 (38) after division by the face area. The width may vary with n. -/
theorem quadratic_scaled_le {δ b α R L : ℝ} (hd : 0<δ) (hb : δ≤b)
    (ha : 0<α) (hR : α≤R) (hn : 0<(n:ℝ))
    (hl : 0<(n:ℝ)*ε^2) (hu : (n:ℝ)*ε^2≤L) :
    ‖(ε:ℂ)^2*quadraticWindow U K (α*ε^2) (δ*n) (b*n)‖≤
    (2*quadraticCost ν*b*R^2*L^3)*(1/(n:ℝ)) := by
  have bp := hd.trans_le hb
  have cp := quadratic_cost_nonneg ν
  have rp := ha.trans_le hR
  have ep : 0<ε^2 := pos_of_mul_pos_right hl hn.le
  have np : 1≤(n:ℝ) := by
    have : 0<n := by exact_mod_cast hn
    exact_mod_cast this
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  calc
    _ ≤ ε^2*(quadraticCost ν*(α*ε^2)^2*((n:ℝ)+1)*(b*n)) :=
      mul_le_mul_of_nonneg_left (quadratic_window_le hν he hs (mul_pos hd hn)
        (mul_le_mul_of_nonneg_right hb hn.le) (mul_pos ha ep)) ep.le
    _ ≤ ε^2*(quadraticCost ν*(R*ε^2)^2*(2*(n:ℝ))*(b*n)) := by
      have h : (n:ℝ)+1≤2*(n:ℝ) := by linarith
      gcongr
    _ = (2*quadraticCost ν*b*R^2*((n:ℝ)*ε^2)^3)*(1/(n:ℝ)) := by
      field_simp
    _ ≤ _ := by gcongr

end
end SlabHeat3D
