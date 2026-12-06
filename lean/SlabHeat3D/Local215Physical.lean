import SlabHeat3D.Local215Cost
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

/-- R24 §4, the local factors in (215). One summable envelope works on
all boards and for all microscopic times in the stated scaled window.
The two marked legs retain t+h, and d other legs retain their power. -/
theorem physical215 {ν : ℝ} (p : 0<ν) (P Q : RealPoly211) (B : ℝ) :
    ∃ R : ℝ,0≤R ∧ ∃ w : RelativeStep → ℝ,(∀ u,0≤w u) ∧ Summable w ∧
      ∀ (n M : ℕ) [NeZero M] {ε : ℝ} (a : 0≤ε) (s : 3*ε<ν^4),
        let U := hartreeEnergyRoot n M p zero_le_one a s
        let F := board211 P Q (energyDriftMatrix U)ᵀ
        (∀ b c i u,|weight215 (outside215 U F) b c i u|≤w u) ∧
        ∀ t : ℝ,0≤t → ε^2*t≤B →
          (∀ b c i u,|weight215 (outside215 U (NormedSpace.exp ((ε^2*t) • F))) b c i u|≤w u) ∧
          ∀ {k d : ℕ} (e : MarkLayout k d) (x : ComplexSlots (SlabCoord (Site n M)) k)
            (h : ℝ) {D : ℝ},0≤D → (∀ τ b,size193 τ U (t+h) e b x≤D) → ∀ σ c,
            size193 σ U h e c (tensor214 (NormedSpace.exp (t • drift214 U ε P Q)) x) ≤
              R^d*((2*(∑' u,w u))^2*D) := by
  obtain ⟨r,rp,H,hp,f⟩ := local_matrices215 p
  obtain ⟨L,lp,g⟩ := f P Q
  let R := max L (Real.exp (B*L))
  have pos : 0≤R := lp.trans (le_max_left _ _)
  let w := fun u => H*R*H*tail215 r u
  have wp : ∀ u,0≤w u := fun u => mul_nonneg (by positivity) (Real.exp_pos _).le
  have ws : Summable w := (summable215 rp).mul_left _
  refine ⟨R,pos,w,wp,ws,?_⟩
  intro n M _ ε a s U F
  obtain ⟨_,_,h,j,m,q⟩ := g n M a s
  have bound (A : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)
      (u : both215 distance215 r A R) :
      ∀ b c i v,|weight215 (outside215 U A) b c i v|≤w v :=
    weight_bound215 (both215.mul triangle215 rp.le (both215.mul triangle215 rp.le j u) h)
  refine ⟨bound F (m.mono (le_max_left _ _)),?_⟩
  intro t ht bt
  have he := (q (ε^2*t)).mono (show Real.exp (|ε^2*t| * L)≤R by
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) ht)]
    exact le_trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right bt lp)) (le_max_right _ _))
  have we := bound _ he
  refine ⟨we,?_⟩
  intro k d e x z D dp read σ c
  have op : ‖NormedSpace.exp (t • drift214 U ε P Q)‖≤R := by
    dsimp only [U]
    rw [split214 p a s]
    have hc : ‖propMatrix192 U t‖≤1 :=
      op192 zero_le_one (coefficient_array_contract p zero_le_one a s ht)
    exact (norm_mul_le _ _).trans ((mul_le_mul hc (op215 rp.le he)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  exact (cost215 p a s P Q t z σ c e x dp read w wp ws we).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) op d)
      (mul_nonneg (sq_nonneg _) dp))

end
end SlabHeat3D.EulerSum
