import SlabHeat3D.New218Tails
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
variable {n M k : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "X" => ComplexSlots J (k+1)
local notation "Y" => ComplexSlots J (k+3)
local notation "Pm" => Equiv.Perm (Fin (k+3))
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "W" => hartreeEnergyRoot n M p zero_le_one a s
open scoped ContDiff Interval
local notation "Z" => gradeMap213 (k:=k+1) (M:=M) p a s
local notation "budget" => (ε*Real.exp (fullGradeExponent ν 1*(((k+3:ℕ):ℝ)+1)^4)≤1/10)

variable {B D : ℝ}

theorem curve_clock218 (hn : 0<n) (hb : 0≤B) (small : budget)
    {x v : ℝ → X} (h : Curve218 B D x v) (L : X →L[ℝ] Y) {C : ℝ} (cp : 0≤C)
    (q : ∀ y,layerSize y≤D → layerSize (L y)≤C) :
    ‖read218 p a s B (L ∘ x)‖≤readCost218 B k*C := by
  refine read_bound218 p a s hn hb small cp (L.continuous.comp h.cv)
    (fun r => L.hasFDerivAt.comp_hasDerivAt r (h.dx r)) ?_
  exact fun r hr => ⟨q _ (h.bound r hr.2).1,q _ (h.bound r hr.2).2⟩

def movePair218 (ν L D : ℝ) (k : ℕ) :=
  legCost218 ν*(((k+3:ℕ):ℝ)*(L*(Real.exp L^(k+3)*(Real.sqrt ((1/ν^2)^3)*D))))

theorem move_clock218 (hn : 0<n) (hb : 0≤B) (small : budget)
    (P Q : RealPoly211) (σ : Pm) (e : LegPair (k+3))
    {t L : ℝ} (ht : 0≤t) (short : ε^2*t≤1) (lp : 0≤L)
    (op : ‖board211 P Q (energyDriftMatrix W)ᵀ‖≤L) (dp : 0≤D)
    {x v : ℝ → X} (h : Curve218 B D x v) :
    ‖read218 p a s B (leg218 W σ e ∘ born218 W (NormedSpace.exp (t • drift214 W ε P Q)) k ∘ x)-
      read218 p a s B (leg218 W σ e ∘ born218 W (propMatrix192 W t) k ∘ x)‖≤
      readCost218 B k*(movePair218 ν L D k*(ε^2*t)) := by
  let A := (leg218 W σ e).comp (born218 W (NormedSpace.exp (t • drift214 W ε P Q)) k)
  let C := (leg218 W σ e).comp (born218 W (propMatrix192 W t) k)
  have cx := curve_cont218 h
  have eq : read218 p a s B ((A-C) ∘ x)=read218 p a s B (A ∘ x)-read218 p a s B (C ∘ x) := by
    unfold read218
    rw [←slab_read_sub p zero_le_one a hn hb
      ((Z).continuous.comp (A.continuous.comp cx)).continuousOn
      ((Z).continuous.comp (C.continuous.comp cx)).continuousOn]
    exact congrArg _ (funext fun r => (Z).map_sub (A (x r)) (C (x r)))
  change ‖read218 p a s B (A ∘ x)-read218 p a s B (C ∘ x)‖≤_
  rw [←eq]
  apply curve_clock218 p a s hn hb small h (A-C) (by unfold movePair218 legCost218; positivity)
  intro y hy
  have u := leg_move218 p a s P Q σ e ht short lp op y hy
  rw [map_sub,←mul_assoc (legCost218 ν)] at u
  exact u

end
end SlabHeat3D.EulerSum
