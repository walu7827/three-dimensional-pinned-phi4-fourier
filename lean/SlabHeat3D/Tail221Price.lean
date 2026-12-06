import SlabHeat3D.Tail221Blocks
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
open scoped ContDiff
open PacketTopology Fin.CommRing
open scoped Real SchwartzMap FourierTransform ComplexConjugate

def size221 (l K : ℕ) (c : ℝ) (i : ℕ) :=
  Real.exp (c*((i:ℝ)+1)^6)*product215 l K i

def pair221 (l K : ℕ) (c : ℝ) (i : ℕ) :=
  Real.exp (c*((i:ℝ)+1)^6)*(product215 l K i/q215 l K i)

def price221 (l K : ℕ) (ν B H A c : ℝ) (i : ℕ) :=
  clockCost220 B*cost221 ν H A (damping214 l K i)
    (pair221 l K c i) (size221 l K c i) (2*(l+i))

theorem price_nonneg221 (l K : ℕ) (ν B c : ℝ) {H A : ℝ} (hp : 0≤H) (ap : 0≤A) (i : ℕ) :
    0≤price221 l K ν B H A c i := by
  have := product_pos215 l K i
  have := q_pos215 l K i
  have := damping_pos215 l K i
  unfold price221 clockCost220 cost221 pair221 size221
  positivity

theorem powers221 (l : ℕ) {a c : ℝ} (ap : 0≤a) (cp : 0≤c) (i d : ℕ) (hd : d≤4) :
    a*(((2*(l+i)+4:ℕ):ℝ)+1)^d+c*((i:ℝ)+1)^6≤
      (a*(2*(l:ℝ)+7)^4+c)*((i:ℝ)+2)^6 := by
  rw [add_mul,mul_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ ap) (by gcongr; linarith)
  have b : (((2*(l+i)+4:ℕ):ℝ)+1)≤(2*(l:ℝ)+7)*((i:ℝ)+2) := by
    push_cast
    nlinarith [Nat.cast_nonneg (α:=ℝ) i,Nat.cast_nonneg (α:=ℝ) l]
  refine (pow_le_pow_right₀ (by simp; positivity) hd).trans
    ((pow_le_pow_left₀ (by positivity) b 4).trans ?_)
  rw [mul_pow]
  gcongr <;> linarith [Nat.cast_nonneg (α:=ℝ) i]

theorem price_bound221 (l K : ℕ) (ν B : ℝ) {H A c : ℝ}
    (hp : 0≤H) (ap : 0≤A) (cp : 0≤c) :
    ∃ C : ℝ,0≤C ∧ ∀ i,price221 l K ν B H A c i≤
      clockCost220 B*((H+H^2+1)*major221 l K C i) := by
  let a := Real.sqrt 2*(H^2*A+1)
  have pa : 0≤a := by unfold a; positivity
  let b := |fullGradeExponent ν 1|+a+2
  have pb : 0≤b := by unfold b; positivity
  let C := b*(2*(l:ℝ)+7)^4+c
  refine ⟨C,by unfold C; positivity,fun i => ?_⟩
  let j := 2*(l+i)+4
  let q := product215 l K i
  let r := q/q215 l K i
  let d := damping214 l K i
  let x := Real.exp (c*((i:ℝ)+1)^6)
  let y := Real.exp (C*((i:ℝ)+2)^6)
  have qp : 0≤q := (product_pos215 ..).le
  have rp : 0≤r := div_nonneg qp (q_pos215 ..).le
  have dp : 0≤d := damping_pos215 ..
  have xp : 0≤x := (Real.exp_pos _).le
  have jp : 0≤(j:ℝ) := by positivity
  have bound (t : ℝ) (ht : t≤b) (m : ℕ) (hm : m≤4) :
      Real.exp (t*((j:ℝ)+1)^m)*x≤y := by
    unfold x y
    rw [←Real.exp_add,Real.exp_le_exp]
    exact (add_le_add (mul_le_mul_of_nonneg_right ht (by positivity)) le_rfl).trans
      (powers221 l pb cp i m hm)
  have h := bound (fullGradeExponent ν 1)
    ((le_abs_self _).trans (show |fullGradeExponent ν 1|≤b by unfold b; linarith)) 4 le_rfl
  have g := (mul_le_mul_of_nonneg_right (factorial_cost221 j pa) xp).trans
    (bound (a+2) (by unfold b; linarith [abs_nonneg (fullGradeExponent ν 1)]) 2 (by decide))
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  change Real.exp (fullGradeExponent ν 1*((j:ℝ)+1)^4)*(H*(x*r)+H^2*(x*q))+
    Real.sqrt (2*(j.factorial:ℝ))*(H^2*(j:ℝ)*(A*(x*q))+d*(x*q))≤
      (H+H^2+1)*(y*(r+q+d*q))
  rw [add_mul (H+H^2),one_mul]
  apply add_le_add
  · have v : H*r+H^2*q≤(H+H^2)*(r+q+d*q) := by
      exact le_trans (add_le_add
        (mul_le_mul_of_nonneg_left (by linarith [mul_nonneg dp qp] : r≤r+q+d*q) hp)
        (mul_le_mul_of_nonneg_left (by linarith [mul_nonneg dp qp] : q≤r+q+d*q) (sq_nonneg H)))
        (le_of_eq (by ring))
    exact le_trans (le_of_eq (by ring)) ((mul_le_mul h v (by positivity)
      (show 0≤y from (Real.exp_pos _).le)).trans_eq (by ring))
  · have v : H^2*A*(j:ℝ)*q+d*q≤(H^2*A+1)*((j:ℝ)+1)*(r+q+d*q) := by
      calc
        _ ≤ (H^2*A+1)*((j:ℝ)+1)*q+(H^2*A+1)*((j:ℝ)+1)*(d*q) :=
          add_le_add (by gcongr <;> linarith)
            (le_mul_of_one_le_left (mul_nonneg dp qp)
              (one_le_mul_of_one_le_of_one_le (by simp [mul_nonneg (sq_nonneg H) ap]) (by linarith)))
        _ ≤ _ := by rw [←mul_add]; gcongr; linarith
    rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
    unfold a at g
    refine le_trans ?_ (mul_le_mul_of_nonneg_right g (by positivity : 0≤r+q+d*q))
    have t := mul_le_mul_of_nonneg_left v
      (show 0≤Real.sqrt 2*Real.sqrt (j.factorial:ℝ)*x by positivity)
    linarith only [t]

theorem price_summable221 (l K : ℕ) (ν B : ℝ) {H A c : ℝ}
    (hp : 0≤H) (ap : 0≤A) (cp : 0≤c) :
    Summable (price221 l K ν B H A c) := by
  obtain ⟨C,h,q⟩ := price_bound221 l K ν B hp ap cp
  exact Summable.of_nonneg_of_le (price_nonneg221 l K ν B c hp ap) q
    (((summable221 l K h).mul_left _).mul_left _)

end
end SlabHeat3D.EulerSum
