import SlabHeat3D.RoundTripAngles
namespace SlabHeat3D
open Complex Finset
open scoped BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- Value and first difference after removing the incident free wave.
A zero contrast and zero initial difference leave the state exactly (1,0). -/
def waveTail (V : ℕ → ℂ) (q : ℂ) (s : ℕ) : ℕ → ℂ × ℂ
  | 0 => (1,0)
  | m+1 =>
    let w := waveTail V q s m
    let d := q^2*w.2+q*V (s+m)*w.1
    (w.1+d,d)

theorem wave_tail_flat (V : ℕ → ℂ) (q : ℂ) (s m : ℕ)
    (h : ∀ r,s≤r → r<s+m → V r=0) : waveTail V q s m=(1,0) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [waveTail,ih (fun r a b => h r a (by omega)),h (s+m) (by omega) (by omega)]
    simp

private theorem wave_start (q : ℂ) (hq : q≠0) (u : ℕ → ℂ) (s : ℕ) :
    let A := reflectionA q u s
    let B := reflectionB q u s
    (1-q^2)*q^s*u (s+1)=A+q^(2*s)*B ∧
    (1-q^2)*q^s*u s=q*A+q^(2*s)*q⁻¹*B := by
  dsimp only [reflectionA,reflectionB]
  rw [mul_comm 2 s,pow_mul,inv_pow]
  constructor <;> field_simp <;> ring

private theorem wave_advance (q : ℂ) (hq : q≠0) (v P A B g h d e X Y : ℂ)
    (hx : X=A*g+P*B*h) (hy : Y=q*A*(g-d)+P*q⁻¹*B*(h-e)) :
    let D := q^2*d+q*v*g
    let E := q⁻¹^2*e+q⁻¹*v*h
    q*((q+q⁻¹+v)*X-Y)=A*(g+D)+P*q^2*B*(h+E) ∧
    q*X=q*A*(g+D-D)+P*q^2*q⁻¹*B*(h+E-E) := by
  dsimp only
  rw [hx,hy]
  constructor <;> field_simp <;> ring

/-- Exact two-wave continuation from any interface s through the actual
remaining potential. The second identity transports the preceding site,
including the original ghost when s=0. No division by 1-q² occurs. -/
theorem two_wave_continuation (a V : ℕ → ℂ) (b q : ℂ) (hq : q≠0) (s m : ℕ)
    (pot : ∀ r,s≤r → r<s+m → a r=q+q⁻¹+V r) :
    let u := leftTransfer a b
    let A := reflectionA q u s
    let B := reflectionB q u s
    let j := s+m
    let g := waveTail V q s m
    let h := waveTail V q⁻¹ s m
    (1-q^2)*q^j*u (j+1)=A*g.1+q^(2*j)*B*h.1 ∧
    (1-q^2)*q^j*u j=q*A*(g.1-g.2)+q^(2*j)*q⁻¹*B*(h.1-h.2) := by
  induction m with
  | zero => simpa [waveTail] using wave_start q hq (leftTransfer a b) s
  | succ m ih =>
    obtain ⟨hx,hy⟩ := ih (fun r l h => pot r l (by omega))
    let u := leftTransfer a b
    let j := s+m
    have step : u (j+1+1)=(q+q⁻¹+V j)*u (j+1)-u j := by
      rw [show u (j+1+1)=a j*u (j+1)-u j from leftTransfer.eq_3 ..,pot j (by dsimp [j]; omega) (by dsimp [j]; omega)]
    have e := wave_advance q hq (V j) (q^(2*j)) (reflectionA q u s) (reflectionB q u s)
      (waveTail V q s m).1 (waveTail V q⁻¹ s m).1 (waveTail V q s m).2 (waveTail V q⁻¹ s m).2 _ _ hx hy
    simp only [waveTail,←Nat.add_assoc,show 2*(s+m+1)=2*(s+m)+2 by omega,pow_add q (2*(s+m)) 2]
    dsimp only at e
    have one := e.1
    have two := e.2
    dsimp only [u,j] at one two step
    rw [step,pow_succ q (s+m)]
    constructor
    · linear_combination one
    · linear_combination two

def contrastSymbol (V : ℕ → ℂ) (q : ℂ) (r : ℕ) := q+q⁻¹+V r

theorem transfer_prefix_eq {a a' : ℕ → ℂ} (b : ℂ) {s : ℕ} (h : ∀ r,r<s → a r=a' r) :
    leftTransfer a b (s+1)=leftTransfer a' b (s+1) ∧ leftTransfer a b s=leftTransfer a' b s := by
  induction s with
  | zero => exact ⟨rfl,rfl⟩
  | succ s ih =>
    obtain ⟨e,f⟩ := ih (fun r hr => h r (by omega))
    exact ⟨by rw [leftTransfer.eq_3,leftTransfer.eq_3,h s (by omega),e,f],e⟩

/-- Stop collecting the incident amplitudes just beyond the first layer.
The other layer enters only through the two normalized continuations. -/
def columnFactor (V : ℕ → ℂ) (b q : ℂ) (R j : ℕ) (reflected : Bool) :=
  let s := min j (R+1)
  let u := leftTransfer (contrastSymbol V q) b
  if reflected then reflectionB q u s*(waveTail V q⁻¹ s (j-s)).1
  else reflectionA q u s*(waveTail V q s (j-s)).1

theorem split_scaled_column (a V : ℕ → ℂ) (b q : ℂ) (hq : q≠0) (R j : ℕ)
    (pot : ∀ r,r<j → a r=contrastSymbol V q r) :
    (1-q^2)*scaledTransfer q (leftTransfer a b) j=
      columnFactor V b q R j false+q^(2*j)*columnFactor V b q R j true := by
  let s := min j (R+1)
  have sj : s≤j := min_le_left ..
  have e := (two_wave_continuation (contrastSymbol V q) V b q hq s (j-s) (fun _ _ _ => rfl)).1
  rw [Nat.add_sub_of_le sj] at e
  rw [scaledTransfer,(transfer_prefix_eq b pot).1,←mul_assoc,e]
  simp only [columnFactor,s,Bool.false_eq_true,if_false,if_true,mul_assoc]

end
end SlabHeat3D
