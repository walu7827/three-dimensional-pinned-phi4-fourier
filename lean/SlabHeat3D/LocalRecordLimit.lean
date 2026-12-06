import SlabHeat3D.RemoveLocalPolynomials
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
local notation "oneSpring" => (by norm_num : (0:ℝ)≤1)

/-- R6 (52) at fixed internal time and fixed record parameters.
The stability witness is only needed on the tail of the original
sequence. The approximation indices disappear before the conclusion. -/
theorem local_record_limit {ν u ℓ : ℝ} (p : 0<ν) (hu : 0≤u)
    (ε : ℕ → ℝ) (m : ℕ → ℕ) [∀ n,NeZero (m n)] (he : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hm : Tendsto m atTop atTop) (l q : ℝ) :
    Integrable (localContraction (lineSymbol ν u) (physicalRecordSymbol ν ℓ l q)) cellLaw ∧
    ∀ η : ℝ,0<η → ∀ᶠ n in atTop,∃ hs : 3*ε n<ν^4,
      let U := hartreeEnergyRoot n (m n) p oneSpring (he n) hs
      ‖signedContraction (periodicTwoTime ν u) (nativeFace U (l*ε n^2/q))-
        (∫ X in (0:ℝ)..1,localContraction (lineSymbol ν u)
          (physicalRecordSymbol ν ℓ l q) X)‖<η := by
  choose C D c d r using fun a : ℕ =>
    local_polynomial_reduction p hu (show 0<1/((a:ℝ)+1) by positivity)
  choose j h b using fun a => ((r a ε m he scale hm l q).and (eventually_ge_atTop a)).exists
  have t : Tendsto j atTop atTop := tendsto_atTop_mono b tendsto_id
  obtain ⟨g,v⟩ := remove_local_polynomials p u ℓ l q c d t
  refine ⟨g,?_⟩
  intro η e
  obtain ⟨a,i,w⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds (half_pos e))).and (Metric.tendsto_nhds.mp v (η/2) (half_pos e))).exists
  rw [dist_eq_norm] at w
  filter_upwards [h a] with n hn
  obtain ⟨hs,s⟩ := hn
  exact ⟨hs,(norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
    ((add_lt_add (s.trans_lt i) w).trans_eq (add_halves η))⟩

end
end SlabHeat3D
