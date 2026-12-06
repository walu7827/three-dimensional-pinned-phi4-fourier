import SlabHeat3D.Bulk205Match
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

/-- Both operator errors are uniform in the board and time variables of
the filter. The width is chosen before those variables. -/
structure Approx205 (l : Filter Ω) (d : ∀ u,ι u → ℕ) (e : ∀ u,κ u → ℕ)
    (A B : ∀ u,Matrix (ι u) (κ u) ℝ) : Prop where
  bound : ∃ C : ℝ,0≤C ∧ ∀ᶠ u in l,‖A u‖≤C ∧ ‖B u‖≤C
  approx : ∀ δ : ℝ,0<δ → ∃ r : ℕ,∀ᶠ u in l,∃ X Y,
    Match205 (d u) (e u) r X Y ∧ ‖A u-X‖≤δ ∧ ‖B u-Y‖≤δ

omit [∀ u,DecidableEq (ι u)] in
theorem approx_exact205 (C : ℝ) (cp : 0≤C) (r : ℕ)
    (q : ∀ᶠ u in l,Match205 (d u) (e u) r (A u) (B u) ∧ ‖A u‖≤C ∧ ‖B u‖≤C) :
    Approx205 l d e A B := by
  refine ⟨⟨C,cp,q.mono fun _ w => w.2⟩,fun δ h => ⟨r,?_⟩⟩
  exact q.mono fun u w => ⟨A u,B u,w.1,by simpa using h.le,by simpa using h.le⟩

omit [∀ u,DecidableEq (ι u)] in
theorem approx_limit205 (q : ∀ δ : ℝ,0<δ → ∃ F G,Approx205 l d e F G ∧
    ∀ᶠ u in l,‖A u-F u‖≤δ ∧ ‖B u-G u‖≤δ) : Approx205 l d e A B := by
  constructor
  · obtain ⟨F,G,h,v⟩ := q 1 zero_lt_one
    obtain ⟨C,c,w⟩ := h.bound
    refine ⟨1+C,by positivity,?_⟩
    filter_upwards [v,w] with u a b
    exact ⟨(norm_le_norm_sub_add _ _).trans (add_le_add a.1 b.1),
      (norm_le_norm_sub_add _ _).trans (add_le_add a.2 b.2)⟩
  · intro δ h
    obtain ⟨F,G,g,v⟩ := q _ (half_pos h)
    obtain ⟨r,w⟩ := g.approx _ (half_pos h)
    refine ⟨r,?_⟩
    filter_upwards [v,w] with u a b
    obtain ⟨X,Y,m,x,y⟩ := b
    exact ⟨X,Y,m,(norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add a.1 x).trans_eq (add_halves _)),
      (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add a.2 y).trans_eq (add_halves _))⟩

theorem Approx205.tr (h : Approx205 l d e A B) :
    Approx205 l e d (fun u => (A u)ᵀ) (fun u => (B u)ᵀ) := by
  obtain ⟨C,c,q⟩ := h.bound
  refine ⟨⟨C,c,q.mono fun u v => by simpa only [transpose_norm192] using v⟩,?_⟩
  intro δ hd
  obtain ⟨r,w⟩ := h.approx δ hd
  refine ⟨r,?_⟩
  filter_upwards [w] with u v
  obtain ⟨X,Y,m,x,y⟩ := v
  exact ⟨Xᵀ,Yᵀ,m.tr,by rwa [←transpose_sub,transpose_norm192],
    by rwa [←transpose_sub,transpose_norm192]⟩

omit [∀ u,DecidableEq (ι u)] in
theorem Approx205.add (h : Approx205 l d e A B) (g : Approx205 l d e F G) :
    Approx205 l d e (fun u => A u+F u) (fun u => B u+G u) := by
  obtain ⟨C,c,q⟩ := h.bound
  obtain ⟨D,b,w⟩ := g.bound
  constructor
  · refine ⟨C+D,add_nonneg c b,?_⟩
    filter_upwards [q,w] with u a z
    exact ⟨(norm_add_le _ _).trans (add_le_add a.1 z.1),(norm_add_le _ _).trans (add_le_add a.2 z.2)⟩
  intro δ hd
  obtain ⟨r,v⟩ := h.approx _ (half_pos hd)
  obtain ⟨s,t⟩ := g.approx _ (half_pos hd)
  refine ⟨r+s,?_⟩
  filter_upwards [v,t] with u i j
  obtain ⟨X,Y,m,x,y⟩ := i
  obtain ⟨H,K,n,a,b⟩ := j
  refine ⟨X+H,Y+K,m.add n,?_,?_⟩
  · rw [add_sub_add_comm]
    exact (norm_add_le _ _).trans ((add_le_add x a).trans_eq (add_halves _))
  · rw [add_sub_add_comm]
    exact (norm_add_le _ _).trans ((add_le_add y b).trans_eq (add_halves _))

omit [∀ u,DecidableEq (ι u)] in
theorem Approx205.scale (h : Approx205 l d e A B) (t : Ω → ℝ) (D : ℝ) (b : 0≤D)
    (w : ∀ u,‖t u‖≤D) :
    Approx205 l d e (fun u => t u • A u) (fun u => t u • B u) := by
  obtain ⟨C,c,q⟩ := h.bound
  constructor
  · refine ⟨D*C,mul_nonneg b c,?_⟩
    filter_upwards [q] with u a
    rw [norm_smul,norm_smul]
    exact ⟨mul_le_mul (w u) a.1 (norm_nonneg _) b,mul_le_mul (w u) a.2 (norm_nonneg _) b⟩
  intro δ hd
  have hp : 0<D+1 := by positivity
  obtain ⟨r,v⟩ := h.approx _ (div_pos hd hp)
  refine ⟨r,?_⟩
  filter_upwards [v] with u i
  obtain ⟨X,Y,m,x,y⟩ := i
  have z : ‖t u‖≤D+1 := (w u).trans (by linarith)
  refine ⟨_,_,m.scale (t u),?_,?_⟩
  · rw [←smul_sub,norm_smul]
    exact (mul_le_mul z x (norm_nonneg _) hp.le).trans_eq (mul_div_cancel₀ _ hp.ne')
  · rw [←smul_sub,norm_smul]
    exact (mul_le_mul z y (norm_nonneg _) hp.le).trans_eq (mul_div_cancel₀ _ hp.ne')

end
end SlabHeat3D.EulerSum
