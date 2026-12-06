import SlabHeat3D.UniformPathDerivatives
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false

open MeasureTheory
open scoped Interval
variable {n M : ℕ} [NeZero M]

/-- The three arguments here are literal angles, possibly complex. -/
def angularAmplitude (V : ℕ → ℂ) (m s : ℝ) (i j : Fin (n+1)) (p : ℕ) (a c : Bool)
    (θ x y : ℂ) :=
  let w := (m:ℂ)+6-2*Complex.cos θ-2*Complex.cos x-2*Complex.cos y
  pathAmplitude V (signedBath s w) (Complex.exp (θ*I)) i j p a c/(2*w)

theorem translated_amplitude (V : ℕ → ℂ) (m s : ℝ) (i j : Fin (n+1)) (p : ℕ) (a c : Bool)
    (θ x y : ℝ) (h : ThreeAngles) :
    angularAmplitude V m s i j p a c (θ+h.1) (x+h.2.1) (y+h.2.2)=
      shiftedAmplitude V m s (anglePoint θ x y) i j p a c h := by
  simp only [angularAmplitude,shiftedAmplitude,shiftedEnergy,shiftedRoot,anglePoint,
    shifted_pair_cos,add_mul,Complex.exp_add]

theorem angular_amplitude_periods (V : ℕ → ℂ) (m s : ℝ) (i j : Fin (n+1)) (p : ℕ) (a c : Bool) :
    let f := angularAmplitude V m s i j p a c
    let P := (2:ℂ)*Real.pi
    ∀ θ x y,f (θ+P) x y=f θ x y ∧ f θ (x+P) y=f θ x y ∧ f θ x (y+P)=f θ x y := by
  intro f P θ x y
  simp only [f,P,angularAmplitude,Complex.cos_add_two_pi,add_mul,Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one,and_self]

variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)

def angularPathSum (k : Face M) (i j : Fin (n+1)) (J : ℕ) (t θ s : ℝ) :=
  let ω := bandFrequency (slabBulkMass hν hε hs n M k) θ
  let V := cutMassContrast hν hε hs n M
  let m := physicalMassSq hν hε hs n M
  ∑ p ∈ range J, ∑ a : Bool, ∑ c : Bool,
    Complex.exp (I*((pathLength i j p a c:ℂ)*θ+((s*ω:ℝ):ℂ)*t))*
      angularAmplitude V m s i j p a c θ (transverseFrequency k.1) (transverseFrequency k.2)

theorem angular_path_sampling (k : Face M) (i j : Fin (n+1)) (J : ℕ) (t θ s : ℝ) :
    let ω := bandFrequency (slabBulkMass hν hε hs n M k) θ
    angularPathSum hν hε hs k i j J t θ s=
      pathAngularSum (cutMassContrast hν hε hs n M) i j J t θ ω (s*ω) := by
  intro ω
  rw [sampled_path_sum hν hε hs k i j J t θ s]
  simp only [angularPathSum,←translated_amplitude,Prod.fst_zero,Prod.snd_zero,add_zero]

def angularSiteMain (i j : Site n M) (J : ℕ) (t : ℝ) :=
  ((2*Real.pi:ℝ):ℂ)⁻¹*faceModeAverage (i.2-j.2) (fun k =>
    ∫ θ in -Real.pi..Real.pi,
      angularPathSum hν hε hs k j.1 i.1 J t θ 1+angularPathSum hν hε hs k j.1 i.1 J t θ (-1))

theorem angular_site_main_eq (i j : Site n M) (J : ℕ) (t : ℝ) :
    angularSiteMain hν hε hs i j J t=sitePathReading hν hε hs i j J t := by
  simp only [angularSiteMain,sitePathReading,angular_path_sampling,one_mul,neg_mul]

/-- One coupling interval serves both the uncut physical error in (26)
and all directional Cauchy estimates for the coefficients of its main term. -/
theorem weighted_angular_paths {ν B : ℝ} (hν : 0<ν) (hb : 0≤B) :
    ∃ E C r L : ℝ,0<E ∧ 3*E<ν^4 ∧ 0<C ∧ 0<r ∧ 0<L ∧ ∃ J N : ℕ,0<J ∧
    ∀ (n M : ℕ) [NeZero M],N≤n → ∀ (ε : ℝ) (hε : 0≤ε) (_ : ε≤E) (hs : 3*ε<ν^4),
      let hg : (0:ℝ)≤1 := by norm_num
      let U := hartreeEnergyRoot n M hν hg hε hs
      (∀ (i j : Site n M) (t : ℝ),0≤t → t≤B*n →
        (1+t)^((7:ℝ)/6)*‖(positionReading U U⁻¹ t i j:ℂ)-angularSiteMain hν hε hs i j J t‖≤C) ∧
      (∀ (i j : Fin (n+1)) (p : ℕ) (a c : Bool) (s θ x y : ℝ),‖s‖=1 →
        ∀ v : ThreeAngles,‖v‖≤1 → ∀ d : ℕ,
        let f := angularAmplitude (cutMassContrast hν hε hs n M) (physicalMassSq hν hε hs n M) s i j p a c
        ‖iteratedDeriv d (fun z : ℂ => f (θ+z*v.1) (x+z*v.2.1) (y+z*v.2.2)) 0‖≤
          d.factorial*pathBound L r p/r^d) := by
  obtain ⟨E,C,ep,sm,cp,J,N,jp,err⟩ := weighted_hartree_path_error hν hb
  obtain ⟨F,r,L,fp,_,rp,lp,der⟩ := physical_path_derivatives hν
  refine ⟨min E F,C,r,L,lt_min ep fp,lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (min_le_left ..) (by norm_num)) sm,cp,rp,lp,J,N,jp,?_⟩
  intro n M inst hn ε hε he hs hg U
  constructor
  · intro i j t ht hw
    rw [angular_site_main_eq]
    exact err n M hn ε hε (he.trans (min_le_left ..)) hs i j t ht hw
  · intro i j p a c s θ x y sign v hv d f
    have h := der n M ε hε (he.trans (min_le_right ..)) hs θ x y s sign v hv i j p a c d
    simpa only [←translated_amplitude,angleLine] using h

end
end SlabHeat3D
