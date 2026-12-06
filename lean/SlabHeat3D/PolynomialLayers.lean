import SlabHeat3D.TrialGeneratorGrowth

namespace SlabHeat3D
open Function
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Ordinary real polynomials of degrees d, d-2, ... . Each linear
factor is a genuine coordinate functional or a linear combination of them.
Padding by two leaves the realized function unchanged. -/
inductive ParityPolynomial (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ℕ → (E → ℝ) → Prop where
  | const (c : ℝ) : ParityPolynomial E 0 (fun _ => c)
  | zero (d : ℕ) : ParityPolynomial E d (fun _ => 0)
  | add {d f g} : ParityPolynomial E d f → ParityPolynomial E d g → ParityPolynomial E d (fun x => f x+g x)
  | scale {d f} (c : ℝ) : ParityPolynomial E d f → ParityPolynomial E d (fun x => c*f x)
  | pad {d f} : ParityPolynomial E d f → ParityPolynomial E (d+2) f
  | factor {d f} (l : E →L[ℝ] ℝ) : ParityPolynomial E d f → ParityPolynomial E (d+1) (fun x => l x*f x)

namespace ParityPolynomial

theorem temperate {d f} (h : ParityPolynomial E d f) : HasTemperateGrowth f := by
  induction h with
  | const => exact HasTemperateGrowth.const _
  | zero => exact HasTemperateGrowth.const _
  | add _ _ hf hg => exact hf.add hg
  | scale c _ hf => exact (HasTemperateGrowth.const c).mul hf
  | pad _ hf => exact hf
  | factor l _ hf => exact l.hasTemperateGrowth.mul hf

theorem linear (l : E →L[ℝ] ℝ) : ParityPolynomial E 1 l := by
  simpa only [mul_one] using factor l (const 1)

theorem sub {d f g} (hf : ParityPolynomial E d f) (hg : ParityPolynomial E d g) :
    ParityPolynomial E d (fun x => f x-g x) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add (hg.scale (-1))

theorem mul {i j f g} (hf : ParityPolynomial E i f) (hg : ParityPolynomial E j g) :
    ParityPolynomial E (i+j) (fun x => f x*g x) := by
  induction hf with
  | const c => simpa using hg.scale c
  | zero i => simp only [zero_mul]; exact zero _
  | add _ _ h1 h2 => simpa only [add_mul] using h1.add h2
  | scale c _ h => simpa only [mul_assoc] using h.scale c
  | @pad d f _ h => simpa only [show d+2+j=d+j+2 by omega] using h.pad
  | @factor d f l _ h => simpa only [show d+1+j=d+j+1 by omega,mul_assoc] using h.factor l

theorem pow {d f} (hf : ParityPolynomial E d f) (k : ℕ) :
    ParityPolynomial E (d*k) (fun x => f x^k) := by
  induction k with
  | zero => simpa using (const (E:=E) 1)
  | succ k ih => simpa only [pow_succ,Nat.mul_succ] using ih.mul hf

theorem finset_sum {ι : Type*} (s : Finset ι) {d : ℕ} {f : ι → E → ℝ}
    (h : ∀ i ∈ s,ParityPolynomial E d (f i)) : ParityPolynomial E d (fun x => ∑ i ∈ s,f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero (E:=E) d
  | insert a s ha ih =>
    simpa only [Finset.sum_insert ha] using (h a (by simp)).add (ih (fun i hi => h i (by simp [hi])))

theorem comp_linear {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {d f} (h : ParityPolynomial E d f) (A : F →L[ℝ] E) : ParityPolynomial F d (f ∘ A) := by
  induction h with
  | const => exact const _
  | zero => exact zero _
  | add _ _ hf hg => exact hf.add hg
  | scale c _ hf => exact hf.scale c
  | pad _ hf => exact hf.pad
  | factor l _ hf => exact hf.factor (l.comp A)

theorem parity {d f} (h : ParityPolynomial E d f) (x : E) : f (-x)=(-1:ℝ)^d*f x := by
  induction h with
  | const => simp
  | zero => simp
  | add _ _ h1 h2 => dsimp only; rw [h1,h2,mul_add]
  | scale c _ h => dsimp only; rw [h]; ring
  | pad _ h => rw [h,pow_add]; ring
  | factor l _ h => dsimp only; rw [map_neg,h,pow_succ]; ring

def directional (v : E) (f : E → ℝ) (x : E) := fderiv ℝ f x v

private def Lower (d : ℕ) (g : E → ℝ) : Prop := match d with
  | 0 => g=fun _ => 0
  | k+1 => ParityPolynomial E k g

private theorem lower {d f} (h : ParityPolynomial E d f) (v : E) : Lower d (directional v f) := by
  induction h with
  | const => funext x; simp [directional]
  | zero d => cases d with
    | zero => funext x; simp [directional]
    | succ d => change ParityPolynomial E d (fun x => fderiv ℝ (fun _ : E => (0:ℝ)) x v); simpa using zero (E:=E) d
  | @add d f g hf hg ih jh =>
    have eq : directional v (fun x => f x+g x)=fun x => directional v f x+directional v g x := by
      funext x; simp [directional,fderiv_fun_add (hf.temperate.1.differentiable (by simp) x)
        (hg.temperate.1.differentiable (by simp) x)]
    rw [eq]; cases d with
    | zero => change directional v f=_ at ih; change directional v g=_ at jh
              rw [ih,jh]; funext; simp
    | succ d => exact (show ParityPolynomial E d _ from ih).add jh
  | @scale d f c hf ih =>
    have eq : directional v (fun x => c*f x)=fun x => c*directional v f x := by
      funext x; simp [directional,fderiv_const_mul (hf.temperate.1.differentiable (by simp) x) c]
    rw [eq]; cases d with
    | zero => change directional v f=_ at ih; rw [ih]; funext; simp
    | succ d => exact (show ParityPolynomial E d _ from ih).scale c
  | @pad d f hf ih =>
    cases d with
    | zero => change directional v f=_ at ih; rw [ih]; exact zero _
    | succ d => exact (show ParityPolynomial E d _ from ih).pad
  | @factor d f l hf ih =>
    have eq : directional v (fun x => l x*f x)=fun x => (l v)*f x+l x*directional v f x := by
      funext x; simp only [directional,fderiv_fun_mul l.differentiableAt (hf.temperate.1.differentiable (by simp) x),
        l.fderiv,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]; ring
    rw [eq]; cases d with
    | zero => change directional v f=_ at ih; rw [ih]; simpa [Lower] using hf.scale (l v)
    | succ d => exact (hf.scale (l v)).add ((show ParityPolynomial E d _ from ih).factor l)

theorem derivative {d f} (h : ParityPolynomial E (d+1) f) (v : E) :
    ParityPolynomial E d (directional v f) := h.lower v

theorem derivative_zero {f} (h : ParityPolynomial E 0 f) (v : E) :
    directional v f=fun _ => 0 := h.lower v

end ParityPolynomial
end
end SlabHeat3D
