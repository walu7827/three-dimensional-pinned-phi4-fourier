import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! # M3, Proposition pr:gap: the triangle argument

Paper (proof of Proposition pr:gap): "It follows that
`∇f^♯(k)-∇f^♯(p)` is parallel to `V(k)-V(p)` whenever the latter is
nonzero. On a noncollinear triangle of velocities the three
proportionality factors agree by addition. Comparing any other velocity
with two vertices gives `∇f^♯=cV+b`."

Here `G` plays `∇f^♯` and `V` the group velocity, with values in any real
vector space; noncollinear means `V(b)-V(a)`, `V(c)-V(a)` linearly
independent.
-/

namespace SlabHeat3D

variable {X W : Type*} [AddCommGroup W] [Module ℝ W]

theorem pair_indep {x y : W} (h : LinearIndependent ℝ ![x,y]) {s t : ℝ} (e : s • x+t • y=0) :
    s=0 ∧ t=0 :=
  (LinearIndependent.pair_iff.1 h) s t e

/-- Comparing with two base points whose difference is already known. -/
theorem triangle_step {G V : X → W} {c0 : ℝ}
    (hpar : ∀ x y,V x ≠ V y → ∃ l : ℝ,G x-G y=l • (V x-V y)) {x u v : X}
    (huv : G v-G u=c0 • (V v-V u)) (hind : LinearIndependent ℝ ![V x-V u,V v-V u]) :
    G x-G u=c0 • (V x-V u) := by
  have hxu : V x ≠ V u := by
    intro h; have := hind.ne_zero 0; simp [h] at this
  have hxv : V x ≠ V v := by
    intro h
    have := pair_indep hind (s:=1) (t:=-1) (by rw [h]; simp)
    norm_num at this
  obtain ⟨μ,hμ⟩ := hpar x u hxu
  obtain ⟨κ,hκ⟩ := hpar x v hxv
  have e : (μ-κ) • (V x-V u)+(κ-c0) • (V v-V u)=0 := by
    have : G v-G u=(G x-G u)-(G x-G v) := by abel
    rw [hμ,hκ,huv] at this
    have h2 : (μ-κ) • (V x-V u)+(κ-c0) • (V v-V u)=
        μ • (V x-V u)-κ • (V x-V v)-c0 • (V v-V u) := by
      simp only [sub_smul,smul_sub]; abel
    rw [h2,← this]; abel
  obtain ⟨h1,h2⟩ := pair_indep hind e
  have : μ=c0 := by linarith
  rw [hμ,this]

/-- **The triangle argument**: `G-c₀V` is constant. -/
theorem triangle_gradient {G V : X → W}
    (hpar : ∀ x y,V x ≠ V y → ∃ l : ℝ,G x-G y=l • (V x-V y)) {a b c : X}
    (hind : LinearIndependent ℝ ![V b-V a,V c-V a]) :
    ∃ c0 : ℝ,∀ x,G x-c0 • V x=G a-c0 • V a := by
  set d1 := V b-V a
  set d2 := V c-V a
  have hd1 : d1 ≠ 0 := hind.ne_zero 0
  have hd2 : d2 ≠ 0 := hind.ne_zero 1
  have hba : V b ≠ V a := fun h => hd1 (by simp [d1,h])
  have hca : V c ≠ V a := fun h => hd2 (by simp [d2,h])
  have hcb : V c ≠ V b := by
    intro h
    have := pair_indep hind (s:=1) (t:=-1) (by simp [d1,d2,h])
    norm_num at this
  obtain ⟨l1,e1⟩ := hpar b a hba
  obtain ⟨l2,e2⟩ := hpar c a hca
  obtain ⟨l3,e3⟩ := hpar c b hcb
  have rel : (l3-l1) • d1+(l2-l3) • d2=0 := by
    have : G c-G b=(G c-G a)-(G b-G a) := by abel
    rw [e1,e2,e3] at this
    have h2 : (l3-l1) • d1+(l2-l3) • d2=l2 • (V c-V a)-l1 • (V b-V a)-l3 • (V c-V b) := by
      simp only [d1,d2,sub_smul,smul_sub]; abel
    rw [h2,← this]; abel
  obtain ⟨r1,r2⟩ := pair_indep hind rel
  have L1 : l1=l3 := by linarith
  have L2 : l2=l3 := by linarith
  refine ⟨l1,fun x => ?_⟩
  -- the known pairs
  have pab : G b-G a=l1 • (V b-V a) := e1
  have pac : G c-G a=l1 • (V c-V a) := by rw [e2,L2,L1]
  have pbc : G c-G b=l1 • (V c-V b) := by rw [e3,L1]
  have fin (u : X) (hu : G x-G u=l1 • (V x-V u)) (hua : G u-l1 • V u=G a-l1 • V a) :
      G x-l1 • V x=G a-l1 • V a := by
    rw [← hua]
    have : G x-l1 • V x-(G u-l1 • V u)=(G x-G u)-l1 • (V x-V u) := by rw [smul_sub]; abel
    rw [← sub_eq_zero,this,hu,sub_self]
  by_cases i1 : LinearIndependent ℝ ![V x-V a,V b-V a]
  · exact fin a (triangle_step hpar pab i1) rfl
  by_cases i2 : LinearIndependent ℝ ![V x-V a,V c-V a]
  · exact fin a (triangle_step hpar pac i2) rfl
  -- both dependent: `V x=V a`
  have hx : V x=V a := by
    by_contra hne
    have w0 : V x-V a ≠ 0 := sub_ne_zero.2 hne
    rw [LinearIndependent.pair_iff] at i1 i2
    push_neg at i1 i2
    obtain ⟨s1,t1,q1,n1⟩ := i1
    obtain ⟨s2,t2,q2,n2⟩ := i2
    have t1ne : t1 ≠ 0 := by
      intro h; rw [h,zero_smul,add_zero] at q1
      exact (n1 ((smul_eq_zero.1 q1).resolve_right w0) h)
    have t2ne : t2 ≠ 0 := by
      intro h; rw [h,zero_smul,add_zero] at q2
      exact (n2 ((smul_eq_zero.1 q2).resolve_right w0) h)
    have s1ne : s1 ≠ 0 := by
      intro h; rw [h,zero_smul,zero_add] at q1
      exact hd1 ((smul_eq_zero.1 q1).resolve_left t1ne)
    -- `t1 d1=-s1 w` and `t2 d2=-s2 w`, so `(s2 t1) d1-(s1 t2) d2=0`
    have : (s2*t1) • d1+(-(s1*t2)) • d2=0 := by
      have a1 : t1 • d1=-(s1 • (V x-V a)) := eq_neg_of_add_eq_zero_right q1
      have a2 : t2 • d2=-(s2 • (V x-V a)) := eq_neg_of_add_eq_zero_right q2
      calc (s2*t1) • d1+(-(s1*t2)) • d2=s2 • (t1 • d1)-s1 • (t2 • d2) := by
            rw [mul_smul,neg_smul,mul_smul]; abel
        _ = 0 := by rw [a1,a2,smul_neg,smul_neg,smul_smul,smul_smul,mul_comm s2 s1]; abel
    obtain ⟨z1,-⟩ := pair_indep hind this
    rcases mul_eq_zero.1 z1 with h|h
    · -- `s2=0` forces `t2 d2=0`
      rw [h,zero_smul,zero_add] at q2
      exact hd2 ((smul_eq_zero.1 q2).resolve_left t2ne)
    · exact t1ne h
  -- compare with `b` and `c`
  have i3 : LinearIndependent ℝ ![V x-V b,V c-V b] := by
    rw [LinearIndependent.pair_iff]
    intro s t e
    have : (-s-t) • d1+t • d2=0 := by
      rw [hx] at e
      have h2 : (-s-t) • d1+t • d2=s • (V a-V b)+t • (V c-V b) := by
        simp only [d1,d2,sub_smul,smul_sub,neg_smul]; abel
      rw [h2,e]
    obtain ⟨z1,z2⟩ := pair_indep hind this
    constructor <;> linarith
  have := triangle_step hpar pbc i3
  refine fin b this ?_
  have : G b-l1 • V b-(G a-l1 • V a)=(G b-G a)-l1 • (V b-V a) := by rw [smul_sub]; abel
  rw [← sub_eq_zero,this,pab,sub_self]

end SlabHeat3D
