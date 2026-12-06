import SlabHeat3D.LocalBessel
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
local notation "H" => Lp ℂ 2 waveLaw
local notation "w" => waveComponent

private theorem entry (v : H) (h : RelativeStep) : ‖w v h‖≤‖v‖ := by
  simpa using component_square v {h}

def waveFour (a b c d : H) := ∑' h,w a h*w b h*w c h*w d h

theorem wave_four_sum (a b c d : H) :
    Summable (fun h => w a h*w b h*w c h*w d h) ∧
    ‖waveFour a b c d‖≤‖a‖*‖b‖*‖c‖*‖d‖ := by
  have e (s : Finset RelativeStep) :
      ∑ h ∈ s,‖w a h*w b h*w c h*w d h‖≤‖a‖*‖b‖*‖c‖*‖d‖ := by
    calc
      _ ≤ ∑ h ∈ s,‖w a h‖*‖w b h‖*‖c‖*‖d‖ := by
        apply sum_le_sum
        intro h _
        simp only [norm_mul]
        gcongr
        · exact entry c h
        · exact entry d h
      _ ≤ _ := by
        rw [←sum_mul,←sum_mul]
        gcongr
        exact (Real.sum_mul_le_sqrt_mul_sqrt s _ _).trans
          (mul_le_mul (component_square a s) (component_square b s)
            (Real.sqrt_nonneg _) (norm_nonneg _))
  have t := (summable_of_sum_le (fun _ => norm_nonneg _) e).of_norm
  exact ⟨t,le_of_tendsto' t.hasSum.norm (fun s => (norm_sum_le _ _).trans (e s))⟩

theorem wave_four_sub (a b c d A B C D : H) :
    waveFour a b c d-waveFour A B C D =
      waveFour (a-A) b c d + waveFour A (b-B) c d +
      waveFour A B (c-C) d + waveFour A B C (d-D) := by
  have h (x y z t : H) : HasSum (fun i => w x i*w y i*w z i*w t i) (waveFour x y z t) :=
    (wave_four_sum x y z t).1.hasSum
  apply ((h a b c d).sub (h A B C D)).unique
  apply ((((h (a-A) b c d).add (h A (b-B) c d)).add (h A B (c-C) d)).add
    (h A B C (d-D))).congr_fun
  intro i
  simp only [waveComponent,inner_sub_right]
  ring

set_option maxHeartbeats 600000 in
theorem wave_four_limit {a b c d : ℕ → H} {A B C D : H}
    (ha : Tendsto a atTop (𝓝 A)) (hb : Tendsto b atTop (𝓝 B))
    (hc : Tendsto c atTop (𝓝 C)) (hd : Tendsto d atTop (𝓝 D)) :
    Tendsto (fun n => waveFour (a n) (b n) (c n) (d n)) atTop (𝓝 (waveFour A B C D)) := by
  have z {x y r s : ℕ → H}
      (t : Tendsto (fun n => ‖x n‖*‖y n‖*‖r n‖*‖s n‖) atTop (𝓝 0)) :
      Tendsto (fun n => waveFour (x n) (y n) (r n) (s n)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) (fun n => (wave_four_sum _ _ _ _).2) t)
  have sub {x : ℕ → H} {X : H} (p : Tendsto x atTop (𝓝 X)) :
      Tendsto (fun n => ‖x n-X‖) atTop (𝓝 0) := by
    simpa using (p.sub (tendsto_const_nhds (x:=X))).norm
  have k (x : H) : Tendsto (fun _ : ℕ => ‖x‖) atTop (𝓝 ‖x‖) := tendsto_const_nhds
  rw [←tendsto_sub_nhds_zero_iff]
  simp_rw [wave_four_sub]
  have h := (((z (x:=fun n => a n-A) (y:=b) (r:=c) (s:=d)
    (by simpa only [zero_mul,mul_zero] using ((((sub ha).mul hb.norm).mul hc.norm).mul hd.norm))).add
    (z (x:=fun _ => A) (y:=fun n => b n-B) (r:=c) (s:=d)
      (by simpa only [zero_mul,mul_zero] using ((((k A).mul (sub hb)).mul hc.norm).mul hd.norm)))).add
    (z (x:=fun _ => A) (y:=fun _ => B) (r:=fun n => c n-C) (s:=d)
      (by simpa only [zero_mul,mul_zero] using ((((k A).mul (k B)).mul (sub hc)).mul hd.norm)))).add
    (z (x:=fun _ => A) (y:=fun _ => B) (r:=fun _ => C) (s:=fun n => d n-D)
      (by simpa only [zero_mul,mul_zero] using ((((k A).mul (k B)).mul (k C)).mul (sub hd))))
  simpa only [add_zero] using h

end
end SlabHeat3D
