import SlabHeat3D.FrozenShortReturn
import SlabHeat3D.WaveFrameLaw
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Matrix
local notation "Field₀" => ℝ → PacketPoint → ℂ
local notation "Poly₀" => SpatialPolynomial → SpatialPolynomial → SpatialPolynomial → PacketPoint → ℂ

/-- One active term of the short-time partition in R9 (77). The three
multipliers are compared before taking products or Haar convolutions. -/
structure NearBare (ν δ t : ℝ) (D X Z : SpatialPolynomial) : Prop where
  chart : ∀ x i j,‖bareSymbol ν x i j-spatialSymbol D x i j‖≤δ
  line : ∀ x i j,‖lineSymbol ν t x i j-spatialSymbol X x i j‖≤δ
  zero : ∀ x i j,‖lineSymbol ν 0 x i j-spatialSymbol Z x i j‖≤δ

structure BareApprox (ν L : ℝ) (a : Field₀) (b : Poly₀) : Prop where
  exactCont : Continuous (Function.uncurry a)
  polyCont : ∀ D X Z,Continuous (b D X Z)
  close : ∀ r : ℝ,0<r → ∀ᶠ δ in 𝓝[>] (0:ℝ),
    ∀ t ∈ Icc (0:ℝ) L,∀ D X Z,NearBare ν δ t D X Z →
      ∀ x : PacketPoint,x.1 ∈ Icc (0:ℝ) 1 → ‖a t x-b D X Z x‖≤r

variable {ν L : ℝ} {a c : Field₀} {b d : Poly₀}

theorem bare_approx_fixed (f : PacketPoint → ℂ) (h : Continuous f) :
    BareApprox ν L (fun _ => f) (fun _ _ _ => f) :=
  ⟨h.comp continuous_snd,fun _ _ _ => h,fun _ p => Eventually.of_forall
    fun _ _ _ _ _ _ _ _ _ => by simpa using p.le⟩

theorem bare_approx_sum (h : BareApprox ν L a b) (g : BareApprox ν L c d) :
    BareApprox ν L (fun t x => a t x+c t x) (fun D X Z x => b D X Z x+d D X Z x) := by
  refine ⟨h.exactCont.add g.exactCont,fun D X Z => (h.polyCont D X Z).add (g.polyCont D X Z),?_⟩
  intro r p
  filter_upwards [h.close _ (half_pos p),g.close _ (half_pos p)] with δ u v
  intro t ht D X Z k x hx
  rw [add_sub_add_comm]
  exact (norm_add_le _ _).trans ((add_le_add (u t ht D X Z k x hx)
    (v t ht D X Z k x hx)).trans_eq (add_halves _))

theorem bare_approx_reverse (h : BareApprox ν L a b) :
    BareApprox ν L (fun t x => a t (reverseWave x)) (fun D X Z x => b D X Z (reverseWave x)) := by
  have c : Continuous reverseWave := by unfold reverseWave; fun_prop
  refine ⟨h.exactCont.comp (continuous_fst.prodMk (c.comp continuous_snd)),
    fun D X Z => (h.polyCont D X Z).comp c,?_⟩
  intro r p
  filter_upwards [h.close r p] with δ u
  exact fun t ht D X Z k x hx => u t ht D X Z k (reverseWave x) hx

theorem bare_field_bound (L : ℝ) (h : Continuous (Function.uncurry a)) :
    ∃ C : ℝ,0≤C ∧ ∀ t ∈ Icc (0:ℝ) L,∀ x : PacketPoint,x.1 ∈ Icc (0:ℝ) 1 → ‖a t x‖≤C := by
  obtain ⟨C,b⟩ := (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_univ (X:=SlabWave))))
    |>.exists_bound_of_continuousOn (f:=Function.uncurry a)
      (s:=Icc (0:ℝ) L ×ˢ (Icc (0:ℝ) 1 ×ˢ Set.univ)) h.continuousOn
  exact ⟨|C|,abs_nonneg _,fun t ht x hx =>
    (b (t,x) ⟨ht,hx,Set.mem_univ _⟩).trans (le_abs_self C)⟩

/-- Different wave arguments are needed inside the convolution. -/
theorem bare_pair_error (h : BareApprox ν L a b) (g : BareApprox ν L c d) (r : ℝ) (p : 0<r) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ t ∈ Icc (0:ℝ) L,∀ D X Z,NearBare ν δ t D X Z →
      ∀ x y : PacketPoint,x.1 ∈ Icc (0:ℝ) 1 → y.1 ∈ Icc (0:ℝ) 1 →
        ‖a t x*c t y-b D X Z x*d D X Z y‖≤r := by
  obtain ⟨A,ap,u⟩ := bare_field_bound L h.exactCont
  obtain ⟨C,cp,v⟩ := bare_field_bound L g.exactCont
  let e := min 1 (r/(A+1+C))
  have pos : 0<e := by unfold e; positivity
  filter_upwards [h.close e pos,g.close e pos] with δ f k
  intro t ht D X Z q x y hx hy
  have i := f t ht D X Z q x hx
  have j := k t ht D X Z q y hy
  have m : ‖b D X Z x‖≤A+1 := by
    have s := norm_add_le (a t x) (b D X Z x-a t x)
    rw [add_sub_cancel,norm_sub_rev] at s
    exact s.trans (add_le_add (u t ht x hx) (i.trans (min_le_left _ _)))
  rw [show a t x*c t y-b D X Z x*d D X Z y=
    b D X Z x*(c t y-d D X Z y)+(a t x-b D X Z x)*c t y by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  refine (add_le_add (mul_le_mul m j (norm_nonneg _) (by positivity))
    (mul_le_mul i (v t ht y hy) (norm_nonneg _) pos.le)).trans ?_
  rw [show (A+1)*e+e*C=e*(A+1+C) by ring]
  exact (le_div_iff₀ (by positivity : 0<A+1+C)).mp (min_le_right _ _)

theorem bare_approx_mul (h : BareApprox ν L a b) (g : BareApprox ν L c d) :
    BareApprox ν L (fun t x => a t x*c t x) (fun D X Z x => b D X Z x*d D X Z x) := by
  refine ⟨h.exactCont.mul g.exactCont,fun D X Z => (h.polyCont D X Z).mul (g.polyCont D X Z),?_⟩
  intro r p
  filter_upwards [bare_pair_error h g r p] with δ u
  exact fun t ht D X Z k x hx => u t ht D X Z k x x hx hx

end
end SlabHeat3D
