import SlabHeat3D.Bulk205Approx
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

variable {Ω : Type} {l : Filter Ω} {ι κ τ : Ω → Type}
  [∀ u,Fintype (ι u)] [∀ u,DecidableEq (ι u)]
  [∀ u,Fintype (κ u)] [∀ u,DecidableEq (κ u)]
  [∀ u,Fintype (τ u)] [∀ u,DecidableEq (τ u)]
  {d : ∀ u,ι u → ℕ} {e : ∀ u,κ u → ℕ} {f : ∀ u,τ u → ℕ}
  {A B F G : ∀ u,Matrix (ι u) (κ u) ℝ}

theorem Approx205.mul {U V : ∀ u,Matrix (κ u) (τ u) ℝ}
    (h : Approx205 l d e A B) (g : Approx205 l e f U V) :
    Approx205 l d f (fun u => A u*U u) (fun u => B u*V u) := by
  obtain ⟨C,c,q⟩ := h.bound
  obtain ⟨D,b,w⟩ := g.bound
  constructor
  · refine ⟨C*D,mul_nonneg c b,?_⟩
    filter_upwards [q,w] with u a z
    exact ⟨(l2_opNorm_mul _ _).trans (mul_le_mul a.1 z.1 (norm_nonneg _) c),
      (l2_opNorm_mul _ _).trans (mul_le_mul a.2 z.2 (norm_nonneg _) c)⟩
  intro δ hd
  obtain ⟨η,p,v⟩ := product_accuracy192 c b hd
  obtain ⟨r,i⟩ := h.approx η p
  obtain ⟨s,j⟩ := g.approx η p
  refine ⟨r+s,?_⟩
  filter_upwards [q,w,i,j] with u a z m n
  obtain ⟨X,Y,k,x,y⟩ := m
  obtain ⟨H,K,t,b,c⟩ := n
  exact ⟨_,_,k.mul t,v _ _ _ _ a.1 z.1 x b,v _ _ _ _ a.2 z.2 y c⟩

variable {X Y : ∀ u,Matrix (ι u) (ι u) ℝ}

theorem Approx205.had {U V : ∀ u,Matrix (ι u) (ι u) ℝ}
    (h : Approx205 l d d X Y) (g : Approx205 l d d U V) :
    Approx205 l d d (fun u => X u ⊙ U u) (fun u => Y u ⊙ V u) := by
  obtain ⟨C,c,q⟩ := h.bound
  obtain ⟨D,b,w⟩ := g.bound
  constructor
  · refine ⟨C*D,mul_nonneg c b,?_⟩
    filter_upwards [q,w] with u a z
    exact ⟨(had_norm205 _ _).trans (mul_le_mul a.1 z.1 (norm_nonneg _) c),
      (had_norm205 _ _).trans (mul_le_mul a.2 z.2 (norm_nonneg _) c)⟩
  intro δ hd
  obtain ⟨η,p,v⟩ := had_accuracy205 c b hd
  obtain ⟨r,i⟩ := h.approx η p
  obtain ⟨s,j⟩ := g.approx η p
  refine ⟨r+s,?_⟩
  filter_upwards [q,w,i,j] with u a z m n
  obtain ⟨X,Y,k,x,y⟩ := m
  obtain ⟨H,K,t,b,c⟩ := n
  exact ⟨_,_,k.had t,v _ _ _ _ a.1 z.1 x b,v _ _ _ _ a.2 z.2 y c⟩

variable [∀ u,Nonempty (ι u)]

theorem one_approx205 : Approx205 l d d (fun _ => 1) (fun _ => 1) := by
  apply approx_exact205 1 zero_le_one 0
  refine Eventually.of_forall fun u => ⟨⟨?_,fun _ _ _ => rfl⟩,by simp,by simp⟩
  intro i j q
  have ne : i≠j := by rintro rfl; omega
  simp [ne]

theorem Approx205.pow (h : Approx205 l d d X Y) (m : ℕ) :
    Approx205 l d d (fun u => X u^m) (fun u => Y u^m) := by
  induction m with
  | zero => simpa only [pow_zero] using (one_approx205 (l:=l) (d:=d))
  | succ m ih => simpa only [pow_succ] using ih.mul h

theorem Approx205.poly (h : Approx205 l d d X Y) (P : Polynomial ℝ) :
    Approx205 l d d (fun u => Polynomial.aeval (X u) P) (fun u => Polynomial.aeval (Y u) P) := by
  induction P using Polynomial.induction_on' with
  | add _ _ i j => simpa only [map_add] using i.add j
  | monomial n a =>
    simpa only [Polynomial.aeval_monomial,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul]
      using (h.pow n).scale (fun _ => a) ‖a‖ (norm_nonneg _) (fun _ => le_rfl)

theorem Approx205.series (h : Approx205 l d d X Y) (m : ℕ) :
    Approx205 l d d (fun u => series192 m (X u)) (fun u => series192 m (Y u)) := by
  induction m with
  | zero =>
    simpa [series192] using (one_approx205 (l:=l) (d:=d)).scale
      (fun _ => 0) 0 le_rfl (fun _ => by simp)
  | succ m ih =>
    let a := (m.factorial : ℝ)⁻¹
    simpa only [series192,sum_range_succ] using
      ih.add ((h.pow m).scale (fun _ => a) ‖a‖ (norm_nonneg _) (fun _ => le_rfl))

theorem Approx205.exp (h : Approx205 l d d X Y) :
    Approx205 l d d (fun u => NormedSpace.exp (X u)) (fun u => NormedSpace.exp (Y u)) := by
  obtain ⟨C,c,b⟩ := h.bound
  apply approx_limit205
  intro δ hd
  obtain ⟨m,η,p,q⟩ := series_accuracy192 c hd
  refine ⟨_,_,h.series m,?_⟩
  filter_upwards [b] with u v
  exact ⟨q _ _ v.1 (by simpa using p.le),q _ _ v.2 (by simpa using p.le)⟩

end
end SlabHeat3D.EulerSum
