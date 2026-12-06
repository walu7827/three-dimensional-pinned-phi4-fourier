import SlabHeat3D.Mixed44Rows
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing ProbabilityTheory
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "Root" => Matrix S S ℝ
local notation "Vol" => slabVolume n M

def leadBound44 (ν : ℝ) := 6*(2*(1+1/ν^2))^5

theorem mixed44_lead {ν : ℝ} (p : 0<ν) (k : ℕ) :
    ReturnFrame (positionLead44 (n:=n) (M:=M) (paths44 ν k)) (leadBound44 ν) := by
  let A : Root := paths44 ν k
  let b := 2*(1+1/ν^2)
  have h := walk44_approx (n:=n) (M:=M) p k
  have g := row_approx_same Vol h.pos h.second
  have c : RowHSApprox Vol (complexStiffness (cubeGreen44 A))
      (complexStiffness (cubeGreen44 A)) (b*b*b) (b*(b*0+b*0)+b*b*0) := by
    change RowHSApprox Vol (fun i j => ((A i j^3:ℝ):ℂ)) (fun i j => ((A i j^3:ℝ):ℂ)) _ _
    simpa only [A,b,complexStiffness,Matrix.map_apply,Complex.ofRealHom_eq_coe,
      Complex.ofReal_pow,Complex.ofReal_mul,pow_succ,pow_zero,one_mul] using row_approx_product (row_approx_product g g) g
  have e := mixed44_scale (period44_mul g (period44_mul c g)).first (6:ℂ)
  have eq : leadBound44 ν=‖(6:ℂ)‖*(b*(b*b*b*b)) := by unfold leadBound44 b; norm_num; ring
  rw [eq]
  change ReturnFrame (positionLead44 A) _
  have t : (fun i j => positionLead44 A i j)=
      fun i j => (6:ℂ)*complexStiffness (A*(cubeGreen44 A*A)) i j := by
    funext i j
    simp [positionLead44,complexStiffness]
  change ReturnFrame (fun i j => positionLead44 A i j) _
  rw [t]
  exact e

variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s

theorem mixed44_position_frame (hp : 0<ε) :
    ReturnFrame (scaledPosition44 U ν ε) (gapCost44 ν) := by
  have g := mixed44_corner (row_approx_same Vol (mul_nonneg (gap_cost44_nonneg p) (sq_nonneg ε))
    (delta44_frame (n:=n) (M:=M) p a s))
  have w := mixed44_scale (A:=Matrix.of fun i j => delta44 U ν ε (.inl i) (.inl j))
    g.first (((ε:ℂ)^2)⁻¹)
  rw [norm_inv,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,
    mul_comm (gapCost44 ν),inv_mul_cancel_left₀ (pow_ne_zero 2 hp.ne')] at w
  simpa only [scaledPosition44,Matrix.of_apply,div_eq_inv_mul] using w

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]

theorem mixed44_paths (ν : ℝ) (k : ℕ) (hm : Tendsto m atTop atTop) :
    ∃ P : Shifts44,∀ᶠ n in atTop,positionLead44 (n:=n) (M:=m n) (paths44 ν k)=P.board := by
  have h := fixed44_paths ν k
  obtain ⟨ι,inst,d,c,r⟩ := fixed44_mul h (fixed44_mul (fixed44_cube h) h)
  refine ⟨⟨ι,inst,d,fun i => 6*(c i:ℂ)⟩,?_⟩
  filter_upwards [r m hm] with n e
  ext i j : 1
  simp only [positionLead44,Matrix.of_apply,e,Shifts44.board,Matrix.sum_apply,move44,
    shiftEntry44,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_sum,mul_sum]
  exact sum_congr rfl fun _ _ => by split <;> simp

end
end SlabHeat3D.EulerSum
