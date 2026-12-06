import SlabHeat3D.Haar205Continuous
import SlabHeat3D.Haar205Wrap
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped ComplexConjugate
variable {ν K δ : ℝ}
local notation "Fn" => PacketPoint → ℂ
variable {f g : Fn}

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]

private theorem wave_polynomial205 (hm : Tendsto m atTop atTop)
    (c : Continuous (fun k : SlabWave => f (0,k))) (d : 0<δ) :
    ∃ g : Fn,Continuous (fun k : SlabWave => g (0,k)) ∧
      (∀ k,‖f (0,k)-g (0,k)‖≤δ) ∧
      ∀ᶠ n in atTop,∀ k : SlabGrid n (m n),finiteCube205 g k=haarCube205 g (gridPoint 0 k).2 := by
  let F := fun (x : PacketPoint) (_ _ : Bool) => f (0,x.2)
  obtain ⟨P,v⟩ := spatial_density F (fun _ _ => c.comp continuous_snd) (fun _ => rfl) d
  refine ⟨bareScalarBlock P,(slab_symbol_continuous P.terms false false).comp
    (continuous_const.prodMk continuous_id),fun k => v (0,k) false false,?_⟩
  obtain ⟨ι,u,R,_,e⟩ := spatial_blocks (m:=m) P false false
  have b : bareScalarBlock P=fun x => ∑ i,rowSymbol (R i) x := funext e
  rw [b]
  filter_upwards [wrap_injective hm (Finset.univ.image (fun i => (R i).step))] with n a k
  exact wrap_cube205 R k a

private theorem local_sample205 (p : 0<ν) (hm : Tendsto m atTop atTop)
    (t : ℝ) {r : ℝ} (hr : 0<r) :
    ∃ U ∈ 𝓝 t,∀ᶠ n in atTop,∀ s ∈ U,∀ k : SlabGrid n (m n),
      ‖gridCube205 ν s k-h205 ν s (gridPoint 0 k).2‖≤r := by
  let K := 1/ν^2+1
  have b : 0<K := by unfold K; positivity
  let δ := min 1 (r/(16*K^2))
  have d : 0<δ := by unfold δ; positivity
  obtain ⟨g,c,e,a⟩ := wave_polynomial205 (f:=link205 ν t) hm (link_cont205 p).curry_right d
  have u (s k) : ‖link205 ν s (0,k)‖≤K :=
    (link_bound205 p s k).trans (le_add_of_nonneg_right zero_le_one)
  have v (k) : ‖g (0,k)‖≤K := by
    have l := norm_add_le (link205 ν t (0,k)) (g (0,k)-link205 ν t (0,k))
    rw [add_sub_cancel,norm_sub_rev] at l
    exact l.trans (add_le_add (link_bound205 p t k) ((e k).trans (min_le_left _ _)))
  refine ⟨{s | ∀ k,‖link205 ν s (0,k)-link205 ν t (0,k)‖≤δ},link_near205 p t d,?_⟩
  filter_upwards [a] with n y s hs k
  have l (w) : ‖link205 ν s (0,w)-g (0,w)‖≤δ+δ :=
    (norm_sub_le_norm_sub_add_norm_sub _ (link205 ν t (0,w)) _).trans (add_le_add (hs w) (e w))
  have x := grid_error205 (add_nonneg d.le d.le) (u s) v l k
  rw [y] at x
  have z := haar_error205 b.le (add_nonneg d.le d.le) (link_cont205 p).curry_right c
    (u s) v l (gridPoint 0 k).2
  rw [norm_sub_rev] at z
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add x z).trans ?_)
  have w : δ*(16*K^2)≤r := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  linarith only [w]

/-- Uniform in the entire sampled grid and the fixed short time window.
The finite cover is taken before increasing either lattice size. -/
theorem sample205 (p : 0<ν) (hm : Tendsto m atTop atTop)
    (T : ℝ) {r : ℝ} (hr : 0<r) :
    ∀ᶠ n in atTop,∀ t ∈ Icc 0 T,∀ k : SlabGrid n (m n),
      ‖gridCube205 ν t k-h205 ν t (gridPoint 0 k).2‖≤r := by
  choose U a b using fun t => local_sample205 p hm t hr
  obtain ⟨s,_,c⟩ := (isCompact_Icc (a:=0) (b:=T)).elim_nhds_subcover U (fun t _ => a t)
  filter_upwards [s.eventually_all.mpr (fun t _ => b t)] with n h t ht k
  obtain ⟨x,hx,v⟩ := mem_iUnion₂.mp (c ht)
  exact h x hx t v k

end
end SlabHeat3D.EulerSum
