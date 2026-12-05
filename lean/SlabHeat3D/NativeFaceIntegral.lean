import SlabHeat3D.PhysicalProductLimit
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
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν oneSpring he hs
local notation "K" => physicalHartree n M hν oneSpring he hs
local notation "vH" => hartreeProfile n M hν oneSpring he hs
local notation "Mat" => Matrix J J ℂ
local notation "Root" => Matrix I I ℝ

/-- A column in the original position and momentum coordinates. -/
def nativeColumn (a : J) : Phase n M :=
  (fun i => (Pi.single a 1 : J → ℝ) (.inl i),fun i => (Pi.single a 1 : J → ℝ) (.inr i))

theorem native_column_chart (W : Root) (a : J) :
    energyChart W (nativeColumn a)=fun b => chartEntry W b a := by
  funext b
  have e : energyChart (1 : Root) (nativeColumn a)=Pi.single a 1 := by
    funext i
    cases i <;> simp [energyChart,nativeColumn]
  rw [energy_chart_sum,e]
  simp [Pi.single_apply,mul_ite]

def nativePort (W : Root) (t : ℝ) (a : J) (o : BathPort M) : ℂ :=
  ((hartreeState W W⁻¹ t (nativeColumn a)).2 (heatSite o):ℂ)

/-- R5 (39), evaluated on columns of the original propagator. Both
ports are counted with their own signs even if the faces coincide. -/
def nativeIntegrand (W : Root) (ξ : ℝ) (a b : J) (t : ℝ) :=
  portPhase ξ t*∑ o : BathPort M,
    nativePort W t a o*(if o.1 then -1 else 1)*nativePort W t b o

def nativeFace (W : Root) (ξ : ℝ) : Mat :=
  fun a b => ∫ t in Ioi (0:ℝ),nativeIntegrand W ξ a b t

theorem native_port_chart (W : Root) (t : ℝ) (a : J) :
    nativePort W t a=complexTrace (fullFaceTrace W) (fun i => complexChart W i a) t := by
  have e := full_face_action W t (energyChart W (nativeColumn a))
  funext o
  change (readPorts (oneStateFlow W t (energyChart W (nativeColumn a))) o:ℂ)=_
  rw [←e,native_column_chart]
  simp only [traceSum,complexTrace,complexChart,Complex.ofReal_sum,Complex.ofReal_mul]

/-- The actual (39) integral is absolutely integrable. Its value is
the (44) product, with a transpose on the left chart removed by symmetry. -/
theorem native_face_identification (ξ : ℝ) :
    (∀ a b,IntegrableOn (nativeIntegrand U ξ a b) (Ioi 0)) ∧
      nativeFace U ξ=chartProduct U (faceHessian U ξ) := by
  let D := complexChart U
  have e (a b : J) : nativeIntegrand U ξ a b=
      portTest (fullFaceTrace U) signedPorts 0 0 ξ (fun i => D i a) (fun i => D i b) := by
    funext t
    simp only [nativeIntegrand,portTest,add_zero,signed_ports_pair,native_port_chart,D]
  have h := full_face_energy (n:=n) (M:=M) hν oneSpring he hs
  refine ⟨fun a b => ?_,?_⟩
  · rw [e]
    exact (h.test_bound (signed_ports_bound M) le_rfl le_rfl ξ _ _).1
  · ext a b
    change (∫ t in Ioi (0:ℝ),nativeIntegrand U ξ a b t)=_
    rw [e,←h.kernel_test (signed_ports_bound M) le_rfl le_rfl]
    have sym : Dᵀ=D := chart_transpose (physical_energy_root_posDef hν oneSpring he hs)
    change cPair (faceHessian U ξ) _ _=(D*Matrix.of (faceHessian U ξ)*D) a b
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply,Matrix.of_apply,Finset.sum_mul]
    rw [sum_comm]
    unfold cPair
    apply sum_congr rfl
    intro i _
    dsimp only
    rw [show D i a=D a i from congrArg (fun T : Mat => T a i) sym]

end
end SlabHeat3D
