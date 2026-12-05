import SlabHeat3D.BareWickRead
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Matrix
local notation "Sym" => PacketPoint → Matrix Bool Bool ℂ

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
local notation "S" => (fun n => Site n (m n))
local notation "E" => (fun n => SlabCoord (S n))

/-- The same fixed polynomial approximates the original short return
and reads the exact bare diagonal in the periodic Wick pairing. The
input order j is fixed during removal of the bare multiplier error τ. -/
def BareReturn {ν : ℝ} (hν : 0<ν) {ε : ℕ → ℝ} (he : ∀ n,0≤ε n)
    (B L η : ℝ) (F : ∀ n,Matrix (S n) (S n) ℝ → Matrix (E n) (E n) ℂ)
    (f : ℕ → Sym) : Prop :=
  let l := shiftSpan B L
  ∀ r : ℝ,0<r → ∀ᶠ j in atTop,∀ τ : ℝ,0<τ →
    ∃ (κ : Type) (_ : Fintype κ) (Q : κ → SlabMode),
      (∀ a,∃ p : ℤ,∃ c : ℂ,∀ y,(Q a).coeff y=c*fourier p (unitAngle y)) ∧
      (∀ x i k,slabSymbol Q (reverseWave x) k i=slabSymbol Q x i k) ∧
      (∀ x : PacketPoint,x.1 ∈ Icc (0:ℝ) 1 → ∀ i k,
        ‖bareIntegralSymbol ν l (f j) x i k-slabSymbol Q x i k‖<τ) ∧
      (∀ {ι : Type} [Fintype ι] (T : ι → ScalarMode) (X : ℝ),X ∈ Icc (0:ℝ) 1 →
        ∀ᶠ n in atTop,
          ‖normalWickPair (n:=n) (M:=m n) (fixedBoard (branchPolynomial T) X) (fixedBoard Q X)-
            (∫ k : SlabWave,scalarPolynomial T (X,k)*
              (∫ t in Ioc 0 l,bareDiagonal ν (f j) t (X,k)) ∂waveLaw)‖<
            τ+(∫ k : SlabWave,‖scalarPolynomial T (X,k)‖ ∂waveLaw)*(4*τ)) ∧
      ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,
        let U := hartreeEnergyRoot n (m n) hν zero_le_one (he n) s
        let T := B*n
        let H := integratedHessian (Ioc 0 (min L T)) (fourthOutput U (F n U)) (η/n)
        hsDistance H (slabQuantize Q)<r ∧
        ‖sourceRead ν 1 (ε n) T (η/n) (cutReturn U (F n U) (min L T) 0 (η/n))-
          sourceRead ν 1 (ε n) T (η/n) (fourthWick U (slabQuantize Q))‖<r

theorem bare_return_limit {ν B L η : ℝ} (hν : 0<ν) {ε : ℕ → ℝ} (he : ∀ n,0≤ε n)
    (hb : 0≤B) (hl : 0≤L) (hm : Tendsto m atTop atTop)
    {F : ∀ n,Matrix (S n) (S n) ℝ → Matrix (E n) (E n) ℂ} {f : ℕ → Sym}
    (c : ∀ j a b,Continuous (fun x => f j x a b))
    (prev : FrozenReturn hν he B L η F f) :
    BareReturn hν he B L η F f := by
  unfold BareReturn
  intro l r rp
  have lp : 0≤l := (shift_span_eventually hb hl).1
  unfold FrozenReturn at prev
  filter_upwards [prev r rp] with j h
  intro τ tp
  have pos : ∀ᶠ δ in 𝓝[>] (0:ℝ),0<δ := self_mem_nhdsWithin
  obtain ⟨δ,u,v,d⟩ := (h.and ((bare_integral_approx hν lp (c j) τ tp).and pos)).exists
  obtain ⟨ι,fi,D,Z,X,w,rule⟩ := shift_rule_exists hν lp d
  letI := fi
  obtain ⟨κ,fk,Q,eq,coeff,actual⟩ := u rule
  letI := fk
  have sym (x i k) : slabSymbol Q (reverseWave x) k i=slabSymbol Q x i k := by
    rw [eq,eq,shift_integral_reverse]
  have q (x : PacketPoint) (hx : x.1 ∈ Icc (0:ℝ) 1) (i k) :
      ‖bareIntegralSymbol ν l (f j) x i k-slabSymbol Q x i k‖<τ := by
    rw [eq]
    exact v rule x hx i k
  refine ⟨κ,fk,Q,coeff,sym,q,?_,actual⟩
  intro α fa T y hy
  exact bare_wick_read hν l (c j) hm Q sym tp y (fun k => q (y,k) hy) T

end
end SlabHeat3D
