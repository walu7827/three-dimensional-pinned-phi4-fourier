import SlabHeat3D.BareTimeTail
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

open Fin.CommRing Matrix ProbabilityTheory
variable {n M : ℕ} [NeZero M] {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν X L : ℝ}
local notation "I" => Site n M
local notation "V" => slabVolume n M
local notation "Fn" => PacketPoint → ℂ
local notation "Side" => PacketPoint → Bool → ℂ

local notation "Entries" => Bool → Bool → PacketPoint → ℂ

/-- The left side of the integrated (78) is now within the (80) error
of minus the half-line work pairing. Identifying the latter with the
collision form is the next, separate step. -/
def BareTailRead (ν C L : ℝ) (f : Fn) : Prop :=
  ∀ᵐ X ∂cellLaw,MemLp (fun k => f (X,k)) 2 waveLaw ∧
    ∀ {ι : Type} [Fintype ι] (T : ι → ScalarMode),
      let h := scalarPolynomial T
      let W := bareInfiniteWork ν h f X
      IntegrableOn W (Ioi 0) ∧
      ‖(∫ k : SlabWave,h (X,k)*(∫ t in Ioc 0 L,bareDiagonal ν (branchMatrix f) t (X,k)) ∂waveLaw)+
        (∫ t in Ioi (0:ℝ),W t)‖≤
        C*(1+L)^(-(1:ℝ)/6)*Real.sqrt (∫ k : SlabWave,‖h (X,k)‖^2 ∂waveLaw)*
          Real.sqrt (∫ k : SlabWave,‖f (X,k)‖^2 ∂waveLaw)

private theorem ray_slice_mem {F : Entries} {f : Fn}
    (h : RayMatrixLimit 0 (fun n _ x => slabSymbol (fejerPolynomial F n) x)
      (fun _ => branchMatrix f)) :
    ∀ᵐ X ∂cellLaw,MemLp (fun k => f (X,k)) 2 waveLaw := by
  filter_upwards [bare_slice_line (bare_ray_input_limit h)] with X a
  obtain ⟨K,p,b⟩ := a.bound
  have c j := (a.cont j).comp
    (continuous_const (y:=(0:ℝ)) |>.prodMk (continuous_const (y:=X) |>.prodMk
      (continuous_id (X:=SlabWave))))
  obtain ⟨_,q,_⟩ := wave_slice p c (fun j => b j 0 ⟨le_rfl,le_rfl⟩)
    (a.limit.mono fun _ e => e 0 ⟨le_rfl,le_rfl⟩)
  exact q

theorem bare_ray_tail (hν : 0<ν) :
    ∃ C : ℝ,0<C ∧ ∀ (m : ℕ → ℕ) [∀ n,NeZero (m n)],Tendsto m atTop atTop →
      ∀ (F : Entries) (f : Fn),
      (∀ L : ℝ,RayMatrixLimit L (fun n _ x => slabSymbol (fejerPolynomial F n) x)
        (fun _ => branchMatrix f)) → ∀ L : ℝ,0≤L → BareTailRead ν C L f := by
  obtain ⟨C,cp,d⟩ := bare_pair_decay hν
  refine ⟨7*C,by positivity,?_⟩
  intro m inst hm F f h L p
  have windows : ∀ᵐ X ∂cellLaw,∀ n : ℕ,∀ {ι : Type} [Fintype ι] (T : ι → ScalarMode),
      IntegrableOn (bareInfiniteWork ν (scalarPolynomial T) f X) (Ioc 0 n) := by
    apply ae_all_iff.mpr
    intro n
    have u := bare_volume_read hν (Nat.cast_nonneg n) hm (h n)
    unfold BareVolumeRead at u
    filter_upwards [u] with X w
    exact fun T => (w T).2.2.1
  have a := bare_volume_read hν p hm (h L)
  unfold BareVolumeRead at a
  unfold BareTailRead
  filter_upwards [a,windows,ray_slice_mem (h 0)] with X v w q
  refine ⟨q,?_⟩
  intro ι fi T
  let g := scalarPolynomial T
  have c : Continuous (fun k : SlabWave => g (X,k)) :=
    (scalar_polynomial_cont T).comp (continuous_const.prodMk continuous_id)
  have u := c.memLp_of_hasCompactSupport (μ:=waveLaw) (p:=2) (HasCompactSupport.of_compactSpace _)
  let K := C*‖u.toLp _‖*‖q.toLp _‖
  have kp : 0≤K := by unfold K; positivity
  have b (t : ℝ) (ht : 0≤t) : ‖bareInfiniteWork ν g f X t‖≤K*(1+t)^(-(7:ℝ)/6) :=
    (d t ht X g f u q).1.trans_eq (by unfold K; ring)
  obtain ⟨i,z⟩ := bare_time_tail p (fun n => w n T) b
  have y : ‖bareInfiniteEndpoint ν g f X L‖≤K*(1+L)^(-(1:ℝ)/6) := by
    refine (d L p X g f u q).2.trans ?_
    apply le_trans (b:=K*(1+L)^(-(7:ℝ)/6)) (le_of_eq (by unfold K; ring))
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)) kp
  refine ⟨i,?_⟩
  dsimp only
  rw [(v T).2.2.2.2,←wave_norm_square u,←wave_norm_square q,
    Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _)]
  have e := (norm_add_le _ _).trans (add_le_add z y)
  rw [show ∀ a b c : ℂ,-a+b+c=c-a+b from fun _ _ _ => by ring]
  exact e.trans_eq (by unfold K; ring)

/-- The same tail constant works for the actual face and reflected
packet, before choosing the short interval or the test. -/
theorem bare_physical_tail (hν : 0<ν) :
    ∃ C : ℝ,0<C ∧ ∀ (L : ℝ),0≤L →
      (∀ ℓ η : ℝ,BareTailRead ν C L (fun x => faceImpactSymbol ν ℓ η ℓ x true)) ∧
      (∀ B : ℝ,0≤B → ∀ (η : ℝ) (g : C(PacketPoint,ℂ)),BareTailRead ν C L (reflectedBulkSymbol ν B η g)) := by
  obtain ⟨C,p,a⟩ := bare_ray_tail hν
  -- The conclusion has no board parameter. The preceding theorem
  -- works along every diverging transverse size sequence.
  have m := a (fun n => n+1) (tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id)
  refine ⟨C,p,fun L hl => ⟨fun ℓ η => ?_,fun B hb η g => ?_⟩⟩
  · refine m (faceMatrixEntry ν ℓ η ℓ) _ ?_ L hl
    intro t
    rw [←ray_face_branch]
    exact ray_face_input hν ℓ η t
  · exact m (bulkEntry ν B η g) _ (fun t => ray_bulk_input hν hb η t g) L hl

end
end SlabHeat3D
