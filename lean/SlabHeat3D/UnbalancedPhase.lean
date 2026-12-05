import SlabHeat3D.ChordTriangle
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

def twoPairs : Finset FourSigns :=
  {![true,true,false,false],![true,false,true,false],![false,true,true,false],
   ![false,false,true,true],![false,true,false,true],![true,false,false,true]}

private theorem three_chords {ν : ℝ} (p : 0<ν) {a b c d : SlabWave} (h : a+b+c+d=0) :
    bareFrequency ν (0,d)<bareFrequency ν (0,a)+bareFrequency ν (0,b)+bareFrequency ν (0,c) := by
  have e : d= -(a+b+c) := eq_neg_of_add_eq_zero_right h
  rw [e]
  have w : bareFrequency ν (0,-(a+b+c))=bareFrequency ν (0,a+b+c) :=
    reverse_frequency ν (0,a+b+c)
  rw [w]
  exact (pinned_strict_triangle p (a+b) c).trans
    (add_lt_add_left (pinned_strict_triangle p a b) _)

private theorem signs_nonzero (a b c d : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (x : a<b+c+d) (y : b<a+c+d) (z : c<a+b+d) (w : d<a+b+c)
    (s : FourSigns) (h : s ∉ twoPairs) :
    waveSign (s 0)*a+waveSign (s 1)*b+waveSign (s 2)*c+waveSign (s 3)*d≠0 := by
  have e : s=![s 0,s 1,s 2,s 3] := by funext i; fin_cases i <;> rfl
  rw [e] at h
  generalize s 0=i,s 1=j,s 2=k,s 3=l at h ⊢
  cases i <;> cases j <;> cases k <;> cases l <;>
    first | exact (h (by decide)).elim | (simp [waveSign]; linarith)

/-- Strict pinning excludes all signs except the six two-against-two
choices on the closed wave tuple. -/
theorem unbalanced_phase_ne {ν : ℝ} (p : 0<ν) {s : FourSigns} (h : s ∉ twoPairs)
    (k : FreeWaves) : wavePhase ν 0 k s≠0 := by
  have t := closed_wave_sum k
  rw [Fin.sum_univ_four] at t
  rw [wavePhase,Fin.sum_univ_four]
  refine signs_nonzero _ _ _ _ (bare_frequency_pos p _) (bare_frequency_pos p _)
    (bare_frequency_pos p _) (bare_frequency_pos p _) (three_chords p ?_) (three_chords p ?_)
    (three_chords p ?_) (three_chords p t) s h <;> linear_combination (norm := abel) t

end
end SlabHeat3D
