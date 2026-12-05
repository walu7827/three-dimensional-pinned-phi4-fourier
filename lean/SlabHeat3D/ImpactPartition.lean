import SlabHeat3D.PhysicalImpact
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Real Topology NNReal ENNReal ComplexConjugate SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "I" => Complex.I

local notation "Z" => Site n M
local notation "E" => SlabCoord (Site n M)
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
local notation "unitSpring" => (by norm_num : (0:ℝ)≤1)
variable (U : Matrix (Site n M) (Site n M) ℝ)
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "A" => hartreeEnergyRoot n M hν unitSpring he hs
local notation "K" => physicalHartree n M hν unitSpring he hs

/-- Split the same half-line as the original Hessian. The endpoints have
zero Lebesgue mass. Within the stopped interval the windows are disjoint. -/
theorem signed_read_partition {d X T k ρ : ℝ} {s : Bool} {J : ℕ}
    (hw : ImpactWindows d X T s k J ρ) (hT : 0≤T) (hn : 0<n)
    (x : E → ℂ) (ξ : ℝ) :
    signedRead A x ξ (Set.Ioi 0)=
      signedRead A x ξ (outsideImpacts n T ρ (impactTime d X s k) J)+
      (∑ i ∈ Finset.range J,signedRead A x ξ (impactInterval n (impactTime d X s k i) ρ))+
      signedRead A x ξ (Set.Ioi (T*n)) := by
  funext a
  let B := T*(n:ℝ)
  let W := fun i => impactInterval n (impactTime d X s k i) ρ
  let H := ⋃ i ∈ Finset.range J,W i
  let f := portTest (fullFaceTrace A) signedPorts 0 0 ξ (Pi.single a 1) x
  have hb : 0≤B := mul_nonneg hT (Nat.cast_nonneg _)
  have sub : H ⊆ Set.Icc 0 B := Set.iUnion₂_subset fun i hi => hw.subset (mem_range.mp hi) n
  have mh : MeasurableSet H := MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => measurableSet_Icc
  have sep (i j : ℕ) (h : i<j) : Disjoint (W i) (W j) := by
    apply Set.disjoint_left.mpr
    intro t hi hj
    exact (mul_lt_mul_of_pos_right (hw.ordered h) (by positivity : (0:ℝ)<n)).not_ge
      (hj.1.trans hi.2)
  have dis : (↑(Finset.range J) : Set ℕ).PairwiseDisjoint W := by
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with h|h
    · exact sep i j h
    · exact (sep j i h).symm
  have u : IntegrableOn f (Set.Ioi 0) volume :=
    ((full_face_energy hν unitSpring he hs).test_bound (signed_ports_bound M)
      le_rfl le_rfl ξ (Pi.single a 1) x).1
  have v : IntegrableOn f (Set.Ioc 0 B) volume := u.mono_set (fun _ ht => ht.1)
  have w : IntegrableOn f (Set.Icc 0 B) volume := (integrableOn_Icc_iff_integrableOn_Ioc).mpr v
  have p := setIntegral_union
    (Set.disjoint_left.mpr (fun _ (ht : _ ∈ Set.Ioc 0 B) (hu : _ ∈ Set.Ioi B) =>
      (not_lt_of_ge ht.2) hu)) measurableSet_Ioi v
    (u.mono_set (Set.Ioi_subset_Ioi hb))
  rw [Set.Ioc_union_Ioi_eq_Ioi hb,←integral_Icc_eq_integral_Ioc] at p
  have r := setIntegral_union (Set.disjoint_left.mpr (fun _ ht hu => ht.2 hu)) mh
    (w.mono_set (Set.diff_subset (t:=H))) (w.mono_set sub)
  rw [Set.diff_union_of_subset sub] at r
  have q := integral_biUnion_finset (Finset.range J) (s:=W) (fun _ _ => measurableSet_Icc)
    dis (fun i hi => w.mono_set (hw.subset (mem_range.mp hi) n))
  have o : outsideImpacts n T ρ (impactTime d X s k) J=Set.Icc 0 B \ H := by
    simp only [outsideImpacts,H,Finset.mem_range,W,B]
  simp only [Pi.add_apply,sum_apply,signedRead,o]
  change (∫ t in Set.Ioi 0,f t)=_
  rw [p,r,show (∫ t in H,f t)=_ from q]

end
end SlabHeat3D
