import SlabHeat3D.HeatIsometry

/-! ARC-3D-001, response.tex 32–35: the signed, untruncated heat of a record
as endpoint kinetic energy plus work of the original potential gradient. -/
namespace SlabHeat3D
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal BigOperators Topology ContDiff
noncomputable section
variable {n M : ℕ} [NeZero M]

def portP (i : BathPort M) (x : Phase n M) := x.2 (heatSite i)
def portGrad (ν g ε : ℝ) (i : BathPort M) (x : Phase n M) :=
  fderiv ℝ (potential ν g ε) x.1 (Pi.single (heatSite i) 1)

theorem portGrad_positionD (ν g ε : ℝ) (i : BathPort M) (x : Phase n M) :
    positionD (heatSite i) (energy ν g ε) x = portGrad ν g ε i x :=
  position_energy_direction ν g ε x.1 x.2 _

theorem portGrad_continuous (ν g ε : ℝ) (i : BathPort M) : Continuous (portGrad (n:=n) ν g ε i) := by
  have hs : ContDiff ℝ ∞ (potential (n:=n) (M:=M) ν g ε) := by unfold potential; fun_prop
  have hd : ContDiff ℝ ∞ (fderiv ℝ (potential (n:=n) (M:=M) ν g ε)) := hs.fderiv_right (by simp)
  exact (hd.continuous.comp continuous_fst).clm_apply continuous_const

def microPath (ν g ε d : ℝ) (z : PreparedSample n M) (t : ℝ) : Phase n M :=
  preparedState ν g ε d t.toNNReal z

def portAmp (d : ℝ) (i : BathPort M) := if i.1 then Real.sqrt (2*(1-d/2)) else Real.sqrt (2*(1+d/2))

def bathImpulse (ν g ε d : ℝ) (z : PreparedSample n M) (i : BathPort M) (t : ℝ) :=
  portAmp d i * (portBrownian i t.toNNReal z - portBrownian i 0 z) -
    ∫ u in (0:ℝ)..t, portP i (microPath ν g ε d z u)

omit [NeZero M] in
private theorem port_geometry (hn : 0 < n) (d : ℝ) (z : PreparedSample n M) (i : BathPort M) (t : ℝ) :
    friction (heatSite (n:=n) i) = 1 ∧
    (actualDrive d z t).2 (heatSite i) = portAmp d i * portBrownian i t.toNNReal z := by
  have h : (0 : Fin (n+1)) ≠ Fin.last n := by
    intro he; have := congrArg Fin.val he; change 0=n at this; omega
  rcases i with ⟨b,a⟩
  cases b <;> simp [friction,heatSite,left,right,actualDrive,bathKick,portAmp,portBrownian,faceRecord,h,Ne.symm h]

/-- The impulse is the integral of the actual reservoir force alone. The
original momentum equation separates it from the internal potential force. -/
theorem prepared_bathImpulse (hn : 0 < n) {ν g ε : ℝ} (hν : 0 < ν) (hg : 0 ≤ g) (hε : 0 ≤ ε)
    (d : ℝ) (z : PreparedSample n M) (i : BathPort M) {t : ℝ} (ht : 0 ≤ t) :
    bathImpulse ν g ε d z i t = portP i (microPath ν g ε d z t) - portP i (microPath ν g ε d z 0) +
      ∫ u in (0:ℝ)..t, portGrad ν g ε i (microPath ν g ε d z u) := by
  let X := microPath ν g ε d z
  have hc : Continuous X := (preparedState_continuous hν hg hε d z).comp continuous_real_toNNReal
  let p := fun u => portP i (X u)
  let F := fun u => portGrad ν g ε i (X u)
  let L : Phase n M →L[ℝ] ℝ := (ContinuousLinearMap.proj (R:=ℝ) (heatSite i)).comp
    (ContinuousLinearMap.snd ℝ (Field n M) (Field n M))
  have hp : Continuous p := L.continuous.comp hc
  have hF : Continuous F := (portGrad_continuous ν g ε i).comp hc
  have hr := (preparedState_record hν hg hε d t.toNNReal z).2 t ⟨ht,by simp [Real.toNNReal_of_nonneg ht]⟩
  have h0 : X 0 = z.1 := by simpa [X,microPath] using preparedState_zero hν hg hε d z
  change X t = z.1 + (∫ u in (0:ℝ)..t, slabDrift ν g ε (X u)) + (actualDrive d z t - actualDrive d z 0) at hr
  have he := congrArg L hr
  simp only [map_add,map_sub] at he
  have hI : IntervalIntegrable (fun u => slabDrift ν g ε (X u)) volume 0 t :=
    ((smooth_slabDrift ν g ε).continuous.comp hc).intervalIntegrable ..
  rw [← h0,← L.intervalIntegral_comp_comm hI] at he
  have hgeo := port_geometry hn d z i
  have hi (u) : L (slabDrift ν g ε (X u)) = -F u - p u := by
    change -positionD (heatSite i) _ _ - friction _ * _ = _
    rw [portGrad_positionD,(hgeo u).1,one_mul]; rfl
  simp_rw [hi] at he
  rw [intervalIntegral.integral_sub (hF.neg.intervalIntegrable ..) (hp.intervalIntegrable ..),
    intervalIntegral.integral_neg] at he
  change p t = p 0 + _ + ((actualDrive d z t).2 (heatSite i) - (actualDrive d z 0).2 (heatSite i)) at he
  rw [(hgeo t).2,(hgeo 0).2,Real.toNNReal_zero] at he
  change portAmp d i * _ - (∫ u in (0:ℝ)..t, p u) = p t-p 0 + ∫ u in (0:ℝ)..t, F u
  linarith only [he]

def faceRecordHeat (ν g ε : ℝ) (T : ℝ) (X : ℝ → Phase n M) (i : BathPort M) : ℝ :=
  ((portP i (X T))^2-(portP i (X 0))^2)/2 +
    ∫ u in (0:ℝ)..T, portP i (X u) * portGrad ν g ε i (X u)

def signedFaceSum (v : BathPort M → ℝ) : ℝ := ((∑ a, v (false,a)) - ∑ a, v (true,a))/2

def recordQ (ν g ε : ℝ) (T : ℝ) (X : ℝ → Phase n M) := signedFaceSum (faceRecordHeat ν g ε T X)

def recordS (T : ℝ) (X : ℝ → Phase n M) := ∫ u in (0:ℝ)..T, sigma (X u).2

def reversedRecord (T : ℝ) (X : ℝ → Phase n M) (u : ℝ) : Phase n M := ((X (T-u)).1,-(X (T-u)).2)

theorem faceRecordHeat_reversed (ν g ε : ℝ) (T : ℝ) (X : ℝ → Phase n M) (i : BathPort M) :
    faceRecordHeat ν g ε T (reversedRecord T X) i = -faceRecordHeat ν g ε T X i := by
  let f := fun u => portP i (X u) * portGrad ν g ε i (X u)
  have he (u) : portP i (reversedRecord T X u) * portGrad ν g ε i (reversedRecord T X u) = -f (T-u) :=
    neg_mul _ _
  unfold faceRecordHeat
  simp_rw [he]
  rw [intervalIntegral.integral_neg,intervalIntegral.integral_comp_sub_left]
  simp only [portP,reversedRecord,sub_self,sub_zero,Pi.neg_apply,even_two.neg_pow]
  dsimp [f,portP]
  ring

theorem recordQ_reversed (ν g ε : ℝ) (T : ℝ) (X : ℝ → Phase n M) :
    recordQ ν g ε T (reversedRecord T X) = -recordQ ν g ε T X := by
  simp only [recordQ,signedFaceSum,faceRecordHeat_reversed,Finset.sum_neg_distrib]; ring

theorem recordS_reversed (T : ℝ) (X : ℝ → Phase n M) : recordS T (reversedRecord T X) = recordS T X := by
  have he (u) : sigma ((reversedRecord T X u).2) = sigma (X (T-u)).2 := by
    simp [reversedRecord,sigma]
  simp only [recordS,he]
  simpa only [sub_self,sub_zero] using intervalIntegral.integral_comp_sub_left (fun u => sigma (X u).2) T (a:=0) (b:=T)

end
end SlabHeat3D
