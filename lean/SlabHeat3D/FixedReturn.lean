import SlabHeat3D.TotalInput
import SlabHeat3D.WeakSubstitution
namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1600000
variable {ν ℓ T B : ℝ}

/-- One frequency integral with its exact prefactor and a fixed tolerance. -/
def TracksReturn (x c : ℂ) (f : ℝ → ℂ) (r : ℝ) : Prop :=
  Integrable f ∧ dist x (c*(∫ t,f t))<r

theorem TracksReturn.add {x y c : ℂ} {f g k : ℝ → ℂ} {r : ℝ}
    (a : TracksReturn x c f (r/2)) (b : TracksReturn y c g (r/2))
    (h : ∀ t,k t=f t+g t) : TracksReturn (x+y) c k r := by
  have e : k=f+g := funext h
  rw [e]
  refine ⟨a.1.add b.1,?_⟩
  rw [integral_add' a.1 b.1,mul_add]
  exact (dist_add_add_le ..).trans_lt ((add_lt_add a.2 b.2).trans_eq (add_halves r))

theorem fixed_sum_cons_pair (a : FixedProduct T) (l : List (FixedProduct T)) (y : ParityTimeSpace T) :
    parityTimePair (fixedSum (a::l)) y=parityTimePair a.vector y+parityTimePair (fixedSum l) y := by
  rw [time_pair_flip,time_pair_flip a.vector,time_pair_flip (fixedSum l)]
  change timeDual y (a.vector+fixedSum l)=timeDual y _+timeDual y _
  exact map_add _ _ _

def MatchesTime (ℓ B : ℝ) (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) : Prop :=
  ∀ a t,0≤t → (∫ η,β a η*portPhase η t)=sourceTimeTest ℓ B a.ψ t

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)] {ε : ℕ → ℝ}
  (p : 0<ν) (he : ∀ n,0≤ε n)
  (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
  (hl : 0<ℓ) {R : ℝ} (hr : 0≤R) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤R*m n)
  (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
local notation "U" => (fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (he n) s)
local notation "C₀" => (fun n (s : 3*ε n<ν^4) => hartreeProfile n (m n) p zero_le_one (he n) s)
local notation "w" => wrappedWindow g
local notation "read" => (fun n s => boardRead (U n s) (C₀ n s) ν (ε n) B)
local notation "cont" => (fun n s hn (hu : cMass (w n)=1) =>
  response_vector_cont (M:=m n) p (he n) s hn hl hu)

def TracksProduct
    (a : FixedProduct (ℓ*B)) (b : 𝓢(ℝ,ℂ)) : Prop :=
  ∀ r : ℝ,0<r → ∀ᶠ n in atTop,∀ (s : 3*ε n<ν^4) (hn : 0<n) (hu : cMass (w n)=1),
    TracksReturn (parityTimePair a.vector (parityWeakVector p ℓ B (cont n s hn hu)))
      ((ε n:ℂ)^2*n) (fun η => b η * read n s (fun t => productInput (U n s) (w n) B t a) η) r

include scale hr aspect hg in
theorem fixed_frequency_choice (hb : 0≤B) :
    ∃ β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ), MatchesTime ℓ B β ∧
      ∀ a, TracksProduct (m:=m) p he hl g a (β a) := by
  have h (a : FixedProduct (ℓ*B)) := packet_parity_return p he scale hl hr aspect hb g hg
    (parityPolynomial a.poly) (parity_polynomial_smooth a.poly).1 a.smooth a.inside
  choose β inv q using h
  refine ⟨β,inv,fun a r rp => ?_⟩
  filter_upwards [q a r rp] with n e s hn hu
  obtain ⟨_,_,_,_,_,i,_,d⟩ := e
  exact ⟨i,d⟩

theorem fixed_return_sum (hb : 0≤B) {β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)}
    (h : ∀ a, TracksProduct (m:=m) p he hl g a (β a)) (l : List (FixedProduct (ℓ*B))) :
    ∀ r : ℝ,0<r → ∀ᶠ n in atTop,∀ (s : 3*ε n<ν^4) (hn : 0<n) (hu : cMass (w n)=1),
      TracksReturn (parityTimePair (fixedSum l) (parityWeakVector p ℓ B (cont n s hn hu)))
        ((ε n:ℂ)^2*n) (read n s (fun t => bulkSumInput (U n s) (w n) B t β l)) r := by
  induction l with
  | nil =>
    intro r rp
    filter_upwards with n s hn hu
    have z : read n s (fun t => bulkSumInput (U n s) (w n) B t β [])=0 :=
      funext fun η => return_read_zero (M:=m n) p (he n) s hn
        (mul_nonneg hb (Nat.cast_nonneg n)) (η/n)
    dsimp only at z
    rw [z,time_pair_flip,←time_dual_apply]
    simp [TracksReturn,fixedSum,rp]
    exact integrable_zero _ _ _
  | cons a l ih =>
    intro r rp
    filter_upwards [h a _ (half_pos rp),ih _ (half_pos rp)] with n q b s hn hu
    rw [fixed_sum_cons_pair]
    exact (q s hn hu).add (b s hn hu)
      (bulk_sum_read_cons (M:=m n) p (he n) s (w n) β hn hb a l)

end
end SlabHeat3D
