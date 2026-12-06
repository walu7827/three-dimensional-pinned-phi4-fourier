import SlabHeat3D.BulkBandRims
import SlabHeat3D.FiniteMirrorHolomorphy
namespace SlabHeat3D
open Complex Finset Filter Set
open scoped Topology BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem rim_bulk_data {d y θ : ℝ} (disp : y^2=d+2-2*Real.cos θ) :
    let z := verticalPoint 0 y
    (upperRoot θ≠0 ∧ ‖upperRoot θ‖=1 ∧ bulkRelation d z (upperRoot θ)) ∧
    (lowerRoot θ≠0 ∧ ‖lowerRoot θ‖=1 ∧ bulkRelation d z (lowerRoot θ)) := by
  intro z
  obtain ⟨s,p⟩ := rim_sum_product θ
  have up : upperRoot θ≠0 := by intro h; rw [h,zero_mul] at p; exact zero_ne_one p
  have lo : lowerRoot θ≠0 := by intro h; rw [h,mul_zero] at p; exact zero_ne_one p
  have inv : lowerRoot θ=(upperRoot θ)⁻¹ := by rw [←one_div]; exact (eq_div_iff up).mpr ((mul_comm ..).trans p)
  have unit : ‖upperRoot θ‖=1 := by
    have n : normSq (upperRoot θ)=1 := by change Real.cos θ*Real.cos θ+Real.sin θ*Real.sin θ=1; nlinarith [Real.sin_sq_add_cos_sq θ]
    rw [Complex.normSq_eq_norm_sq] at n; nlinarith [norm_nonneg (upperRoot θ)]
  have cy : (y:ℂ)^2=(d:ℂ)+2-2*(Real.cos θ:ℂ) := by exact_mod_cast disp
  have rel : upperRoot θ+lowerRoot θ=2+(d:ℂ)+z^2 := by rw [s,vertical_imaginary_square,cy]; ring
  exact ⟨⟨up,unit,by unfold bulkRelation; rwa [←inv]⟩,
    ⟨lo,by rw [inv,norm_inv,unit,inv_one],by unfold bulkRelation; rwa [inv,inv_inv,add_comm,←inv]⟩⟩

theorem bulk_edge_limit {d y : ℝ} (hd : 0<d) {τ : ℂ} (unit : τ^2=1) (edge : 2+(d:ℂ)-(y:ℂ)^2=2*τ) :
    Tendsto (contourSmallRoot d) (𝓝[offBulkBands d] (verticalPoint 0 y)) (𝓝 τ) := by
  let z := verticalPoint 0 y
  have zero : z^2+(y:ℂ)^2=0 := by rw [vertical_imaginary_square,neg_add_cancel]
  have h : Continuous (fun w : ℂ => ‖w^2+(y:ℂ)^2‖) := by fun_prop
  have conv : Tendsto (fun w : ℂ => ‖w^2+(y:ℂ)^2‖) (𝓝 z) (𝓝 0) := by simpa only [zero,norm_zero] using (h.continuousAt (x:=z)).tendsto
  apply Metric.tendsto_nhds.mpr; intro ε ep
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (conv.eventually_lt_const (sq_pos_of_pos ep))] with w off b
  obtain ⟨nz,small,rel⟩ := off_bands_root_spec hd off
  rw [dist_eq_norm]; exact (sq_lt_sq₀ (norm_nonneg _) ep.le).mp ((bulk_edge_distance unit edge rel nz small.le).trans_lt b)

variable {n M : ℕ} [NeZero M] {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)

theorem continuousAt_finite_kernel_pair (k : Face M) (i j : Fin (n+1)) (J : ℕ) {z ρ : ℂ}
    (hn : ρ≠0) (ha : slabFaceA hν hε hs n M k z ρ≠0) :
    ContinuousAt (fun (p : ℂ × ℂ) => finiteMirrorGreen hν hε hs n M k p.1 p.2 i j J) (z,ρ) := by
  let u := fun (p : ℂ × ℂ) => slabTransfer hν hε hs n M k p.1
  have uc (s : ℕ) : ContinuousAt (fun p => u p s) (z,ρ) := by
    have h : DifferentiableAt ℂ (fun w => slabTransfer hν hε hs n M k w s) z := by
      apply differentiableAt_left_transfer _ (differentiableAt_const _ |>.sub differentiableAt_id)
      intro l; unfold normalCoefficient; split <;> fun_prop
    exact h.continuousAt.comp (continuous_fst.continuousAt (x:=(z,ρ)))
  let A := fun (p : ℂ × ℂ) => slabFaceA hν hε hs n M k p.1 p.2
  let B := fun (p : ℂ × ℂ) => slabFaceB hν hε hs n M k p.1 p.2
  have am : ContinuousAt A (z,ρ) := by
    change ContinuousAt (fun (p : ℂ × ℂ) => p.2^_*(u p _-p.2*u p _)) _; fun_prop
  have bm : ContinuousAt B (z,ρ) := by
    change ContinuousAt (fun (p : ℂ × ℂ) => p.2⁻¹^_*(p.2*u p _-p.2^2*u p _)) _; fun_prop (disch := assumption)
  change A (z,ρ)≠0 at ha
  have qm : ContinuousAt (fun (p : ℂ × ℂ) => slabRoundTrip hν hε hs n M k p.1 p.2) (z,ρ) := by
    change ContinuousAt (fun (p : ℂ × ℂ) => (B p/A p)^2*p.2^(2*n)) _; fun_prop (disch := assumption)
  have fm : ContinuousAt (fun (p : ℂ × ℂ) => slabNumerator hν hε hs n M k p.1 p.2 i j) (z,ρ) := by
    change ContinuousAt (fun (p : ℂ × ℂ) => p.2*(1-p.2^2)*(p.2^_*(p.2^_*u p _)*(p.2^_*u p _))/A p^2) _
    have a2 := pow_ne_zero 2 ha; fun_prop (disch := assumption)
  apply fm.mul
  exact tendsto_finset_sum (range J) (fun p _ => (qm.pow p).tendsto)

private theorem pair_lim {z u : ℂ} {s : Set ℂ} {r : ℂ → ℂ} {F : ℂ × ℂ → ℂ}
    (c : ContinuousAt F (z,u)) (lim : Tendsto r (𝓝[s] z) (𝓝 u)) :
    Tendsto (fun w => F (w,r w)) (𝓝[s] z) (𝓝 (F (z,u))) := by
  have idlim : Tendsto (fun w : ℂ => w) (𝓝[s] z) (𝓝 z) := nhdsWithin_le_nhds
  exact c.tendsto.comp (idlim.prodMk_nhds lim)

/-- Limits of the full truncated normal Green kernel on the two banks.
At either double root its intact numerator vanishes at fixed size. -/
theorem physical_finite_band_limits {ν : ℝ} (hν : 0<ν) :
    ∃ E : ℝ,0<E ∧ 3*E<ν^4 ∧ ∀ (n M : ℕ) [NeZero M]
    (ε : ℝ) (hε : 0≤ε) (_ : ε≤E) (hs : 3*ε<ν^4) (k : Face M) (i j : Fin (n+1)) (J : ℕ) (y : ℝ),
    let d := slabBulkMass hν hε hs n M k
    let z := verticalPoint 0 y
    let G := finiteModeValue hν hε hs k i j J
    let g := fun u => finiteMirrorGreen hν hε hs n M k z u i j J
    (∀ θ : ℝ,0<Real.sin θ → y^2=d+2-2*Real.cos θ →
      Tendsto G (𝓝[{w : ℂ | w.re≠0 ∧ 0≤w.re*w.im}] z) (𝓝 (g (lowerRoot θ))) ∧
      Tendsto G (𝓝[{w : ℂ | w.re≠0 ∧ w.re*w.im≤0}] z) (𝓝 (g (upperRoot θ)))) ∧
    (∀ τ : ℂ,τ^2=1 → 2+(d:ℂ)-(y:ℂ)^2=2*τ → Tendsto G (𝓝[offBulkBands d] z) (𝓝 0)) := by
  obtain ⟨σ,E,δ,C,sp,ep,sm,dp,_,bound⟩ := physical_face_scattering_strip hν
  refine ⟨E,ep,sm,?_⟩
  intro n M inst ε hε he hs k i j J y d z G g
  have dm : 0<d := (sq_pos_of_pos hν).trans_le (physical_background_interval hν hε he hs k).1
  have strip : |z.re|≤σ := by simpa [z,verticalPoint] using sp.le
  have cont (u : ℂ) (nz : u≠0) (unit : ‖u‖=1) (rel : bulkRelation d z u) :=
    continuousAt_finite_kernel_pair hν hε hs k i j J nz
      (norm_pos_iff.mp (dp.trans_le (bound n M ε hε he hs k z u strip nz unit.le rel).1))
  constructor
  · intro θ sine disp
    obtain ⟨⟨au,an,ar⟩,bu,bn,br⟩ := rim_bulk_data disp
    obtain ⟨l,r⟩ := bulk_band_limits dm sine disp
    have ll := pair_lim (cont _ bu bn br) l
    have rr := pair_lim (cont _ au an ar) r
    exact ⟨ll,rr⟩
  · intro τ sq edge
    have nz : τ≠0 := by rintro rfl; norm_num at sq
    have unit : ‖τ‖=1 := by have e := congrArg norm sq; rw [norm_pow,norm_one] at e; nlinarith [norm_nonneg τ]
    have rel : bulkRelation d z τ := by
      have inv : τ⁻¹=τ := by apply inv_eq_of_mul_eq_one_right; simpa only [pow_two] using sq
      unfold bulkRelation; rw [inv,vertical_imaginary_square]; linear_combination -edge
    have cv := bulk_edge_limit dm sq edge
    have b := pair_lim (cont _ nz unit rel) cv
    have zero : g τ=0 := by simp [g,finiteMirrorGreen,slabNumerator,sq]
    rw [←zero]; exact b

end
end SlabHeat3D
