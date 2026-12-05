import SlabHeat3D.MorseLocalInverse
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


local notation "Fn" => MorsePoint → ℝ

/-- Freeze the coefficients at q. The actual square completion uses q=x. -/
def morseTriangle (a b c d e f : Fn) (q x : MorsePoint) : MorsePoint :=
  (x.1,![a q*(x.2 0+b q*x.2 1+c q*x.2 2),d q*(x.2 1+e q*x.2 2),f q*x.2 2])

theorem morse_triangle_inverse {a b c d e f : Fn}
    (ca : ContDiffAt ℝ ⊤ a 0) (cb : ContDiffAt ℝ ⊤ b 0)
    (cc : ContDiffAt ℝ ⊤ c 0) (cd : ContDiffAt ℝ ⊤ d 0)
    (ce : ContDiffAt ℝ ⊤ e 0) (cf : ContDiffAt ℝ ⊤ f 0)
    (na : a 0≠0) (nd : d 0≠0) (nf : f 0≠0) :
    ∃ G,LocalMorsePair (fun x => morseTriangle a b c d e f x x) G := by
  let T := morseTriangle a b c d e f
  let F := fun x => T x x
  have z : F 0=0 := by
    refine Prod.ext rfl ?_
    funext i
    fin_cases i <;> simp [F,T,morseTriangle]
  have s {g : MorsePoint → MorsePoint} (h : ContDiffAt ℝ ⊤ g 0) :
      ContDiffAt ℝ ⊤ (fun q => T q (g q)) 0 := by
    have w (i) := contDiffAt_pi.mp h.snd i
    refine h.fst.prodMk (contDiffAt_pi.mpr (fun i => ?_))
    fin_cases i
    · exact ca.mul (((w 0).add (cb.mul (w 1))).add (cc.mul (w 2)))
    · exact cd.mul ((w 1).add (ce.mul (w 2)))
    · exact cf.mul (w 2)
  have u : ContDiffAt ℝ ⊤ F 0 := s contDiffAt_id
  apply morse_local_inverse z u
  rw [injective_iff_map_eq_zero]
  intro x hx
  let γ := fun t : ℝ => t • x
  have v : HasDerivAt γ x 0 := by simpa using (hasDerivAt_id' (0:ℝ)).smul_const x
  have o : γ 0=0 := zero_smul _ _
  have j : DifferentiableAt ℝ (fun q => T q x) (γ 0) := by
    rw [o]
    exact (s (g:=fun _ => x) contDiffAt_const).differentiableAt (by simp)
  have g := (hasDerivAt_id' (0:ℝ)).smul (j.hasFDerivAt.comp_hasDerivAt 0 v)
  have m : (fun t : ℝ => t • T (γ t) x)=F ∘ γ := by
    funext t
    apply Prod.ext
    · rfl
    · funext i
      fin_cases i <;> simp [F,T,morseTriangle,γ] <;> ring
  change HasDerivAt (fun t : ℝ => t • T (γ t) x) _ 0 at g
  rw [m] at g
  have w : DifferentiableAt ℝ F (γ 0) := by rw [o]; exact u.differentiableAt (by simp)
  have t : T 0 x=0 := by
    simpa only [Function.comp_apply,o,zero_smul,one_smul,add_zero,zero_add,hx] using
      g.unique (w.hasFDerivAt.comp_hasDerivAt 0 v)
  have t₂ : f 0*x.2 2=0 := congrArg (fun q : MorsePoint => q.2 2) t
  have y₂ := (mul_eq_zero.mp t₂).resolve_left nf
  have t₁ : d 0*(x.2 1+e 0*x.2 2)=0 := congrArg (fun q : MorsePoint => q.2 1) t
  have y₁ : x.2 1=0 := by simpa [y₂] using (mul_eq_zero.mp t₁).resolve_left nd
  have t₀ : a 0*(x.2 0+b 0*x.2 1+c 0*x.2 2)=0 := congrArg (fun q : MorsePoint => q.2 0) t
  have y₀ : x.2 0=0 := by simpa [y₁,y₂] using (mul_eq_zero.mp t₀).resolve_left na
  have tx : (T 0 x).1=(0:MorsePoint).1 := congrArg Prod.fst t
  refine Prod.ext tx ?_
  funext i
  fin_cases i
  · exact y₀
  · exact y₁
  · exact y₂

end
end SlabHeat3D
