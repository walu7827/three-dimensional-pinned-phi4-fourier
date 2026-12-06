import SlabHeat3D.Band204Strip
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {n M : ℕ} [NeZero M] {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
open Matrix
local notation "D" => (energyDriftMatrix U)ᵀ
local notation "K" => physicalHartree n M p zero_le_one a s

theorem forward204 : ‖U‖≤forwardCost ν 1 :=
  op192 (zero_le_one.trans (forward_cost_one zero_le_one)) (forward_root_bound p zero_le_one a s)

theorem inside_norm204 (d : ℕ) : ‖mask204 d*K‖≤forwardCost ν 1^2 := by
  rw [←physical_energy_root_square p zero_le_one a s,sq]
  have g := forward204 (n:=n) (M:=M) p a s
  have q := (norm_mul_le U U).trans (mul_le_mul g g (norm_nonneg _) ((norm_nonneg _).trans g))
  exact (norm_mul_le (mask204 d) (U*U)).trans
    ((mul_le_mul (mask_norm204 d) q (norm_nonneg _) zero_le_one).trans (le_of_eq (one_mul _)))

theorem edge_norm204 (d : ℕ) : ‖edge204 d K‖≤forwardCost ν 1^2+forwardCost ν 1^2 := by
  have q := inside_norm204 (n:=n) (M:=M) p a s d
  exact (norm_sub_le (mask204 d*K) (mask204 d*K*mask204 d)).trans (add_le_add q ((norm_mul_le (mask204 d*K) (mask204 d)).trans
    ((mul_le_mul q (mask_norm204 d) (norm_nonneg (mask204 d : Mat)) (sq_nonneg _)).trans (le_of_eq (mul_one _)))))

theorem first204 (hn : 0<n) (d : ℕ) :
    mom204 (mask204 d)*D+mom204 (mask204 0)=low204 (mask204 d*U) := by
  rw [drift204 p a s hn]
  simp [mom204,low204,fromBlocks_multiply,fromBlocks_add,mask_mul204 (Nat.zero_le d)]

theorem second204 (hn : 0<n) (d : ℕ) :
    mom204 (mask204 d)*D^2+mom204 (mask204 0)*D= -mom204 (mask204 d*K) := by
  rw [sq,←mul_assoc,←add_mul,first204 p a s hn,drift204 p a s hn,
    ←physical_energy_root_square p zero_le_one a s]
  simp [low204,mom204,fromBlocks_multiply,fromBlocks_neg,mul_assoc]

private theorem lift204 (A B : Mat) : mom204 A*mom204 B=mom204 (A*B) := by
  simp [mom204,fromBlocks_multiply]

omit [NeZero M] in
private theorem diff204 (A B : Mat) : mom204 (A-B)=mom204 A-mom204 B := by
  simp [mom204,sub_eq_add_neg,fromBlocks_neg,fromBlocks_add]

/-- Solve the second momentum equation for the next band. The inner
block retains the transverse operator and the Hartree diagonal. -/
theorem step_band204 {d : ℕ} (hn : 2*d+2<n) (r : ℕ) :
    mom204 (mask204 (d+1))*D^r =
      mom204 (mask204 d)*D^r-mom204 ((edge204 d K)ᵀ) *
        (mom204 (mask204 d)*D^(r+2)+mom204 (mask204 0)*D^(r+1)+
          mom204 (mask204 d*K)*(mom204 (mask204 d)*D^r)) := by
  have e := congrArg mom204 (edge_square204 (M:=M) p a s hn)
  rw [diff204,←lift204] at e
  have q := second204 (n:=n) (M:=M) p a s (by omega) d
  rw [show D^(r+2)=D^2*D^r by rw [pow_add,pow_mul_comm],pow_succ' D r,
    ←mul_assoc (mom204 (mask204 d)),←mul_assoc (mom204 (mask204 0)),←add_mul,q,
    ←mul_assoc (mom204 (mask204 d*K)),lift204,←add_mul,
    show -mom204 (mask204 d*K)+mom204 (mask204 d*K*mask204 d)= -mom204 (edge204 d K) by
      rw [edge204,diff204]; abel,
    neg_mul,mul_neg,sub_neg_eq_add,←mul_assoc,e,sub_mul]
  abel

end
end SlabHeat3D.EulerSum
