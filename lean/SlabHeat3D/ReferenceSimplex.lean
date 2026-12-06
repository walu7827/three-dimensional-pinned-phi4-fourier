import SlabHeat3D.RecordSimplex
import SlabHeat3D.ReferenceTimePair
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
open Matrix
open scoped Matrix MatrixOrder
variable {n : ℕ}
local notation "N" => Fin (n+1)
variable {M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "oneSpring" => (by norm_num : (0:ℝ)≤1)
local notation "Mat" => Matrix J J ℂ
local notation "RM" => Matrix J J ℝ
local notation "Root" => Matrix I I ℝ
local notation "V" => slabVolume n M
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν oneSpring he hs
local notation "K" => physicalHartree n M hν oneSpring he hs
local notation "Ph" => Phase n M
local notation "ρ" => referenceGibbs U
local notation "vH" => hartreeProfile n M hν oneSpring he hs
open ProbabilityTheory
local notation "Ω" => PreparedSample n M
local notation "μ" => Measure.prod ρ (bathLaw M)
local notation "TG" => Function.HasTemperateGrowth
local notation "D" => decodeEnergy U⁻¹

/-- R1, H_{H,Pᴴ}. The simplex is parametrised by a,b>0, a+b<s,
with u=s-a-b. There is one division by the face area. -/
def referenceSimplex (W : Root) (c : Field n M) (s : ℝ) :=
  simplexSlice (fun z => referenceRecordPair W c z.2.1 z.2.2 z.1) s/(area M:ℂ)

def tentReading (k : ℝ → ℂ) (t : ℝ) := ∫ s in (0:ℝ)..t,((1-s/t:ℝ):ℂ)*k s

theorem reference_simplex_reading {t : ℝ} (ht : 0<t) :
    IntervalIntegrable (fun s => ((1-s/t:ℝ):ℂ)*referenceSimplex U vH s) volume 0 t ∧
    tentReading (referenceSimplex U vH) t=
      ((V:ℂ)*frequencyMean (recordInner U K) t+timeQuadratic U K t)/(area M:ℂ) := by
  obtain ⟨i,h⟩ := reference_time_pair (n:=n) (M:=M) hν he hs ht
  obtain ⟨j,k⟩ := record_simplex_integral ht
    (fun z => referenceRecordPair U vH z.2.1 z.2.2 z.1) i
  simp only [tentReading,referenceSimplex,←mul_div_assoc]
  refine ⟨j.div_const _,?_⟩
  rw [intervalIntegral.integral_div,k,←h]
  rfl

/-- R1 middle window, with y=zt and endpoints za,zb. -/
def middleReading (z a b : ℝ) (k : ℝ → ℂ) :=
  ∫ y in z*a..z*b,((y*Real.exp (-y):ℝ):ℂ)*tentReading k (y/z)

theorem middle_reading_time {z : ℝ} (hz : 0<z) (a b : ℝ) (k : ℝ → ℂ) :
    middleReading z a b k=
      ∫ t in a..b,(recordWeight z t:ℂ)*tentReading k t := by
  let f := fun y => ((y*Real.exp (-y):ℝ):ℂ)*tentReading k (y/z)
  have h := intervalIntegral.integral_comp_mul_left (a:=a) (b:=b) f hz.ne'
  have e : middleReading z a b k=z • (∫ t in a..b,f (z*t)) := by
    rw [h,smul_smul,mul_inv_cancel₀ hz.ne',one_smul]
    rfl
  rw [e,Complex.real_smul,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [f,mul_div_cancel_left₀ _ hz.ne',recordWeight,neg_mul]
  push_cast
  ring

end
end SlabHeat3D
