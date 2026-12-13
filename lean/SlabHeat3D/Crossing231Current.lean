import SlabHeat3D.Crossing231Phase
import SlabHeat3D.Crossing231Edge
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
open scoped NNReal ENNReal Real Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8192

open Matrix
open scoped Matrix
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ

open PacketTopology
open scoped ComplexConjugate

theorem flux_error231 (V : Mat) (x : J → ℂ) (w : I → ℂ) (p q : ℂ) (hx : cMass x=1)
    (hp : pRow229 n M *ᵥ x=p • w) :
    ‖fluxForm229 V (fun i => conj (x i)) x-(-1/2*conj p*q)*link231 w‖≤
      2*cLength (qRow229 V⁻¹ *ᵥ x-q • w) := by
  let y := pRow229 n M *ᵥ (fun i => conj (x i))
  have f : (fun i => conj ((p • w) i))=y := by
    rw [←hp,p_row229]
    exact (p_row229 (fun i => conj (x i))).symm
  have u : cLength y≤1 := by
    apply (mom_length231 _).trans
    simp only [cLength,cMass,Complex.norm_conj]
    exact (show cLength x=1 by rw [cLength,hx,Real.sqrt_one]).le
  have d (a b : I → ℂ) : bond229 y a-bond229 y b=bond229 y (a-b) := by
    have j : jump229 (a-b)=jump229 a-jump229 b := by
      funext i
      simp only [jump229,Pi.sub_apply]
      ring
    rw [bond229,bond229,bond229,j,dotProduct_sub,mul_sub]
  rw [←bond_wave231,f,fluxForm229,d]
  exact (bond_bound231 _ _).trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (by norm_num) u) (coeff_nonneg _))

open PacketTopology Matrix
open scoped ComplexConjugate SchwartzMap FourierTransform Matrix
variable {ν ℓ X : ℝ} (hν : 0<ν) {m : ℕ → ℕ} [∀ n,NeZero (m n)]
    {ε : ℕ → ℝ} (he : ∀ n,0≤ε n) (hs : ∀ n,3*ε n<ν^4)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (p : ∀ n,Face (m n)) {y z : WaveCircle}
    (hy : Tendsto (fun n => gridAngle (p n).1) atTop (𝓝 y))
    (hz : Tendsto (fun n => gridAngle (p n).2) atTop (𝓝 z))
    (g : 𝓢(ℝ,ℂ)) (hg : HasCompactSupport (fun u : ℝ => (𝓕 g) u))
    (s : Bool) (k : ℝ) (hg1 : (∫ x,‖g x‖^2)=1) (hx : X ∈ Set.Ioo (0:ℝ) 1)
    {b : ∀ n,Fin (n+1)} (hb : Tendsto (fun n : ℕ => ((Fin.val (b n)):ℝ)/n) atTop (𝓝 X))
local notation "U" => (fun n => hartreeEnergyRoot n (m n) hν zero_le_one (he n) (hs n))
local notation "P" => (fun n => slabFlight (n:=n) hν (he n) (hs n) (p n) s k (Fin.val (b n)) g)
local notation "Ω" => (fun n => bandFrequency (slabBulkMass hν (he n) (hs n) n (m n) (p n)) k)
local notation "Z" => (fun n => slabPacket (wrappedWindow g n) ((b n,p n,s),(k:WaveCircle)))
local notation "A" => (fun n => fourier ((Fin.val (b n)):ℤ) (k:WaveCircle))
local notation "D" => limitingNormalMass ν y z
local notation "R" => (fun n => fun i : Site n (m n) => Z n (Sum.inl i))
local notation "Q" => (fun n => qRow229 (U n)⁻¹ *ᵥ Z n)

local notation "W" => (fun n => flightLift (p n) (normalPacket (wrappedWindow g n) (b n) (k:WaveCircle)))
local notation "ω" => bandFrequency D k
local notation "cq" => (energyPolar s false/(ω:ℂ))

include scale hy hz hg hg1 hx hb in
theorem current_wave231 :
    let e := fourier 1 (k:WaveCircle)
    Tendsto (fun n => fluxForm229 (U n) (fun i => conj (Z n i)) (Z n)) atTop
      (𝓝 ((-1/2*conj (energyPolar s true)*cq)*(conj (1+e)*(e-1)))) := by
  intro e
  obtain ⟨m0,t⟩ := edge231 p g k hg1 hx hb
  have a := wave_limit231 hν he hs scale p hy hz g hg s k hg1 hx hb
  let d := -1/2*conj (energyPolar s true)*cq
  let l := conj (1+e)*(e-1)
  have r := ((a.const_mul 2).add ((t.const_mul (2+‖1+e‖)).const_mul ‖d‖)).add
    ((m0.ofReal.const_mul (d*l)).sub_const (d*l)).norm
  simp only [Complex.ofReal_one,mul_one,sub_self,norm_zero,mul_zero,add_zero] at r
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ r
  filter_upwards [wave_norm231 p g s k hg1 (b:=b)] with n h
  let f := fluxForm229 (U n) (fun i => conj (Z n i)) (Z n)
  have j := flux_error231 (U n) (Z n) (W n) (energyPolar s true) cq h.2
    (wave_part231 p g s k (b:=b) n).2
  have z := mul_le_mul_of_nonneg_left (link_error231 (W n) e h.1) (norm_nonneg d)
  rw [←norm_mul,mul_sub,←mul_assoc d (conj (1+e)*(e-1))] at z
  change ‖f-d*l‖≤_
  refine (norm_sub_le_norm_sub_add_norm_sub f (d*l*(cMass (lo231 (W n)):ℂ)) _).trans (add_le_add ?_ le_rfl)
  exact (norm_sub_le_norm_sub_add_norm_sub f (d*link231 (W n)) _).trans (add_le_add j z)

end
end SlabHeat3D
