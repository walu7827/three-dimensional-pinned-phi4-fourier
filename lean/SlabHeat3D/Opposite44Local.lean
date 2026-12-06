import SlabHeat3D.Period44Replacement
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing ProbabilityTheory
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)

variable {ι : Type} [Fintype ι] (L : ι → SlabMode)
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]

/-- Measure concentration after applying a fixed finite translation
matrix, including shifts across the periodic seam in the approximation. -/
def centeredMode44 (X : ℝ) (t : SlabMode) : SlabMode :=
  {t with coeff := fun r => ((r-X:ℝ):ℂ)*t.coeff r
          continuous := (Complex.continuous_ofReal.comp
            (continuous_id.sub continuous_const)).mul t.continuous}

def modeRead44 (v : J → ℂ) (i : J) := ∑ j,slabQuantize L i j*v j

def distance44 (X : ℝ) (v : J → ℂ) (i : J) :=
  ((rowPosition (packetSite i).1-X:ℝ):ℂ)*v i

theorem centeredMode44_read (X : ℝ) (v : J → ℂ) :
    packetResidual (slabQuantize (centeredMode44 X ∘ L)) 0 v=distance44 X (modeRead44 L v) := by
  funext i
  simp only [packetResidual,zero_mul,sub_zero,modeRead44,distance44,slab_quantize_action,
    mode_matrix_action,Function.comp_apply,centeredMode44,modeStep,mul_sum,mul_ite,mul_zero,mul_assoc]

theorem centeredMode44_symbol (x : PacketPoint) (i j : Bool) :
    slabSymbol (centeredMode44 x.1 ∘ L) x i j=0 := by
  simp [slabSymbol,modeSymbol,modeValue,centeredMode44]

theorem opposite44_center (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    {X : ℝ} (hx : X ∈ Ioo (0:ℝ) 1) {b : ℕ → ℝ}
    (hb : Tendsto (fun n : ℕ => b n/n) atTop (𝓝 X))
    {p : ∀ n,Face (m n)} {y z : WaveCircle}
    (hy : Tendsto (fun n => gridAngle (p n).1) atTop (𝓝 y))
    (hz : Tendsto (fun n => gridAngle (p n).2) atTop (𝓝 z)) (s : Bool) (k : ℝ) :
    Tendsto (fun n => cLength (packetResidual (slabQuantize (n:=n) (centeredMode44 X ∘ L)) 0
      (centredPolar g (b n) (p n) s k))) atTop (𝓝 0) := by
  obtain ⟨r,hr,close⟩ := moving_centre_row hx hb
  let T := centeredMode44 X ∘ L
  obtain ⟨C,_,c⟩ := slab_quantize_bound T
  have e := moving_centre_frame g hg hx hr close p s k
  have h := polynomial_packet_limit g hg hx hr hy hz s (k:WaveCircle) T
  have a (n : ℕ) (i : SlabCoord (Site n (m n))) :
      symbolPacket (wrappedWindow g n) ((r n,p n,s),(k:WaveCircle))
        (slabSymbol T (X,(k:WaveCircle),y,z)) i=0 := by
    have w := centeredMode44_symbol L (X,(k:WaveCircle),y,z)
    simp only [symbolPacket,spatialLift,T,w,zero_mul,sum_const_zero,mul_zero]
  simp_rw [a,sub_zero] at h
  have b := (residual_close (A:=fun n => slabQuantize (n:=n) (M:=m n) T)
    (Eventually.of_forall fun n => c n (m n)) 0 e).mp
    (by simpa only [show ∀ (n : ℕ) (v : SlabCoord (Site n (m n)) → ℂ),
        packetResidual (slabQuantize T) 0 v=(fun i => ∑ j,slabQuantize T i j*v j) from
        fun n v => by funext i; simp [packetResidual],packetRow] using h)
  simpa only [residual_scale,coeff_smul,Complex.norm_exp_ofReal_mul_I,one_mul] using b

end
end SlabHeat3D.EulerSum
