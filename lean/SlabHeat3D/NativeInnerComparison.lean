import SlabHeat3D.RecordTimeCut
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
open Matrix
open scoped Matrix
local notation "oneSpring" => (by norm_num : (0:ℝ)≤1)

/-- R5 (40) to the inner integral of (42), at one record time and
one real Fourier variable. The order is truncation, phase removal on
the original board, then replacement of the internal covariance only. -/
theorem native_inner_comparison {ν b A : ℝ} (p : 0<ν) (hb : 0≤b) (ha : 0≤A) :
    ∃ E C : ℝ, 0<E ∧ 3*E<ν^4 ∧ 0<C ∧
    ∀ (n M : ℕ) [NeZero M], (n:ℝ)≤A*M →
    ∀ (ε : ℝ) (hε : 0≤ε) (_ : ε≤E) (s : 3*ε<ν^4) (l t T : ℝ),
      0≤T → T≤t → t≤b*n →
      let W := hartreeEnergyRoot n M p oneSpring hε s
      let H := physicalHartree n M p oneSpring hε s
      let P := nativeFace W (l/t)
      ‖(∫ u in (0:ℝ)..t,portPhase (l/t) u*signedContraction (nativeTwoTime W H⁻¹ u) P)-
        (∫ u in (0:ℝ)..T,signedContraction (periodicTwoTime ν u) P)‖≤
        12*C*((1+T)^(-(1/6):ℝ)+min 2 (|l/t| *T))+
          shortContractionCost ν*(T+T^2)*(ε+Real.sqrt (1/((n:ℝ)+1))) := by
  obtain ⟨E,C,hE,hE',hc,h⟩ := native_record_decay p hb ha
  refine ⟨E,C,hE,hE',hc,?_⟩
  intro n M inst aspect ε hε e s l t T hT ht le W H P
  have a := record_time_cut hT ht hc.le (l/t)
    (native_record_continuous (n:=n) (M:=M) p hε s (l/t))
    (fun u hu => h n M aspect ε hε e s (l/t) u hu.1 (hu.2.trans le))
  have k := short_integral_comparison (n:=n) (M:=M) p hε s (l/t) hT
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add a k)

end
end SlabHeat3D
