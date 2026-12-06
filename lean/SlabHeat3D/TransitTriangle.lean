import SlabHeat3D.TransitSource

namespace SlabHeat3D
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
include hν hg hε

def transitSourcePair (n M : ℕ) [NeZero M] (ν g ε r : ℝ) :=
  ∫ x, transitSource x * equilibriumTransition ν g ε ((n:ℝ)*r) transitSource x ∂gibbs n M ν g ε

theorem physical_transit_pair (hn : 0<n) (r : ℝ) :
    transitSourcePair n M ν g ε r=((n:ℝ)/area M)*sourceCorrelation n M ν g ε ((n:ℝ)*r) := by
  let c := Real.sqrt ((n:ℝ)/area M)
  let t := (n:ℝ)*r
  let G := gibbs n M ν g ε
  have hA : 0<area M := by unfold area; have := NeZero.pos M; positivity
  have hc : c^2=(n:ℝ)/area M := Real.sq_sqrt (by positivity)
  have he (x : Phase n M) : equilibriumTransition ν g ε t transitSource x=
      c*equilibriumTransition ν g ε t (fun y => sigma y.2) x := by
    unfold equilibriumTransition transitSource; rw [integral_const_mul]
  rw [sourceCorrelation_transition hν hg hε hn]
  change (∫ x,c*sigma x.2*equilibriumTransition ν g ε t transitSource x ∂G)=_
  simp_rw [he]
  have h (x : Phase n M) : c*sigma x.2*(c*equilibriumTransition ν g ε t (fun y => sigma y.2) x)=
      c^2*(sigma x.2*equilibriumTransition ν g ε t (fun y => sigma y.2) x) := by ring
  simp_rw [h]; rw [integral_const_mul,hc]

/-- The original bath response and its equilibrium second moment are the
same transit-time triangle, with exactly the normalization B=√(n/D) σ. -/
theorem physical_transit_triangle (hn : 0<n) {s : ℝ≥0} (hs : 0<s) :
    let T : ℝ≥0 := n*s
    let J := deriv (meanPhysicalHeat n M ν g ε T) 0/(area M*(T:ℝ))
    let Q := fun z : PreparedSample n M => recordQ ν g ε T (microPath ν g ε 0 z)
    let V := (∫ z,Q z^2 ∂preparedLaw n M ν g ε)/(2*area M*(T:ℝ))
    let A := 1/2-∫ r in (0:ℝ)..s,(1-r/(s:ℝ))*transitSourcePair n M ν g ε r
    J=A ∧ V=A := by
  let T : ℝ≥0 := n*s
  have hn0 : 0<(n:ℝ) := by exact_mod_cast hn
  have hs0 : 0<(s:ℝ) := hs
  have ht : 0<T := mul_pos (by exact_mod_cast hn) hs
  have hM : 0<area M := by unfold area; have := NeZero.pos M; positivity
  let c := sourceCorrelation n M ν g ε
  let w := fun u : ℝ => (1-u/(T:ℝ))*c u
  have h (r : ℝ) : (1-r/(s:ℝ))*transitSourcePair n M ν g ε r=
      (1/area M)*((n:ℝ)*w ((n:ℝ)*r)) := by
    rw [physical_transit_pair hν hg hε hn]
    dsimp only [w,c]
    change _=(1/area M)*((n:ℝ)*((1-(n:ℝ)*r/((n:ℝ)*(s:ℝ)))*_))
    field_simp [hn0.ne',hs0.ne',hM.ne']
  have scale : ((n:ℝ)*∫ r in (0:ℝ)..s,w ((n:ℝ)*r))=∫ u in (0:ℝ)..T,w u := by
    simpa only [smul_eq_mul,mul_zero,T,NNReal.coe_mul,NNReal.coe_natCast] using
      intervalIntegral.smul_integral_comp_mul_left (a:=0) (b:=(s:ℝ)) w (n:ℝ)
  have wgt : (∫ r in (0:ℝ)..s,(1-r/(s:ℝ))*transitSourcePair n M ν g ε r)=
      (1/area M)*∫ u in (0:ℝ)..T,w u := by
    simp_rw [h]; rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,scale]
  have hq := (physical_net_heat_response (M:=M) hν hg hε hn (T:=T) ht).1
  have hv := equilibrium_V_correlation (M:=M) hν hg hε hn (T:=T) ht
  dsimp only
  rw [wgt]
  exact ⟨hq.trans hv,hv⟩

end
end SlabHeat3D
