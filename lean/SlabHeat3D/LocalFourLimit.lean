import SlabHeat3D.WaveSlice
import SlabHeat3D.WaveFourBound
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
local notation "F" => PacketPoint → ℂ
variable {X K : ℝ}

def SliceControl (X K : ℝ) (f : ℕ → F) (g : F) : Prop :=
  ∃ p : ∀ n,MemLp (fun k => f n (X,k)) 2 waveLaw,
  ∃ q : MemLp (fun k => g (X,k)) 2 waveLaw,
    (∀ n,‖(p n).toLp _‖≤K) ∧
    Tendsto (fun n => (p n).toLp _) atTop (𝓝 (q.toLp _))

private theorem identify {a b c d : F}
    (p : MemLp (fun k => a (X,k)) 2 waveLaw) (q : MemLp (fun k => b (X,k)) 2 waveLaw)
    (r : MemLp (fun k => c (X,k)) 2 waveLaw) (s : MemLp (fun k => d (X,k)) 2 waveLaw) :
    localFour a b c d X=waveFour (p.toLp _) (q.toLp _) (r.toLp _) (s.toLp _) := by
  simp only [localFour,waveFour,component_local p,component_local q,component_local r,component_local s]

theorem local_four_limit {a b c d : ℕ → F} {A B C D : F}
    (p : SliceControl X K a A) (q : SliceControl X K b B)
    (r : SliceControl X K c C) (s : SliceControl X K d D) :
    Tendsto (fun n => localFour (a n) (b n) (c n) (d n) X) atTop
      (𝓝 (localFour A B C D X)) ∧
    ∀ n,‖localFour (a n) (b n) (c n) (d n) X‖≤K*K*K*K := by
  obtain ⟨i,I,u,t⟩ := p
  obtain ⟨j,J,v,w⟩ := q
  obtain ⟨k,L,y,z⟩ := r
  obtain ⟨l,M,e,h⟩ := s
  have g n := identify (i n) (j n) (k n) (l n)
  simp_rw [g,identify I J L M]
  refine ⟨wave_four_limit t w z h,fun n => (wave_four_sum _ _ _ _).2.trans ?_⟩
  have hk := (norm_nonneg _).trans (u n)
  gcongr
  · exact u n
  · exact v n
  · exact y n
  · exact e n

end
end SlabHeat3D
