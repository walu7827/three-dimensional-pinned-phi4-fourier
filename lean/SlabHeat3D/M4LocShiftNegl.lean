import SlabHeat3D.M4SumCoarse3
import SlabHeat3D.M4RhoNegl
import SlabHeat3D.M4LayerNegl

/-!
# M4: the localization and shift errors of le:gr-sum are negligible along the sequence

growing.tex, le:gr-loc: the second and fourth lines hold "with negligible errors" on coarse tensors.
For `gr_sum_slab_coarse3` these are `locErr3` and `shiftErr3`. Along a sequence with the
tensor size `F`, the degree `j`, the cut `T` and `H` coarse, `nε^2` bounded, the layer bound
`layerB(n^{-1/8})` negligible (`negl_layerB`), the periodic commutator `J_b` negligible
(`negl_cper`), the row cut `R` coarse with `e^{2Hκ}e^{-τ_0R}\le1/n` and `e^{TK}e^{-cR}\le1/n`, and the
cube error `(12/(N+1))^{1/4}` negligible, both are negligible (`negl_shiftErr3`, `negl_locErr3`).
-/

namespace SlabHeat3D
open Filter Topology

variable {nS : ℕ → ℕ}

theorem negl_inv_n (hn : Tendsto nS atTop atTop) : Negl nS (fun k => 1/(nS k:ℝ)) := by
  refine (negl_rpow (nS:=nS) 1 one_pos).mono ?_
  filter_upwards [npos_eventually hn] with k hk
  rw [Real.rpow_neg_one,one_div]

/-- **`shiftErr3` is negligible along the sequence.** -/
theorem negl_shiftErr3 (hn : Tendsto nS atTop atTop) {ν : ℝ} (jS : ℕ → ℕ) (hj : Coarse nS (fun k => (jS k:ℝ)))
    {saS HS FS JS TS εS δS : ℕ → ℝ} (RS : ℕ → ℕ) {Q κ τ₀ Bd ℓ1 : ℝ} (hQ : 0 ≤ Q) (hBd : 0 ≤ Bd)
    (hℓ : 0 ≤ ℓ1) (hε0 : ∀ k,0 ≤ εS k) (hnε : ∀ k,(nS k:ℝ)*εS k^2 ≤ ℓ1)
    (hsa0 : ∀ k,0 ≤ saS k) (hsa : Coarse nS saS) (hH0 : ∀ k,0 ≤ HS k) (hH : Coarse nS HS)
    (hF0 : ∀ k,0 ≤ FS k) (hF : Coarse nS FS)
    (hmL : Negl nS (fun k => layerB ν (εS k) (nS k) (δS k) (jS k) (FS k))) (hJ : Negl nS JS) (hT : ∀ k,1 ≤ TS k)
    (hR : Coarse nS (fun k => (RS k:ℝ)))
    (hcut : ∀ᶠ k in atTop,Real.exp (2*HS k*κ)*Real.exp (-τ₀*RS k) ≤ 1/nS k) :
    Negl nS (fun k => shiftErr3 ν (εS k) κ τ₀ Q (HS k) Bd (saS k) (RS k) (jS k) (nS k) (δS k) (FS k) (JS k) (TS k)) := by
  set Cr := 3*(1/ν^2)/(2*ν)
  have hr : ∀ k,rootShiftC ν (εS k)=Cr*εS k := fun k => by unfold rootShiftC; simp only [Cr]; ring
  set j := fun k => (jS k:ℝ)
  set R := fun k => (RS k:ℝ)
  set mL := fun k => layerB ν (εS k) (nS k) (δS k) (jS k) (FS k)
  have pa : Negl nS (fun k => j k*saS k*(j k*(Cr*εS k*(2*HS k)*FS k))) :=
    ((negl_eps hn hℓ hnε).mul_coarse hn ((((hj.mul hn hsa).mul hn hj).mul hn (Coarse.const hn Cr)).mul hn
      ((Coarse.const hn 2).mul hn hH |>.mul hn hF))).mono (Eventually.of_forall fun k => le_of_eq (by
        congr 1; ring))
  have pb : Negl nS (fun k => j k*saS k*(j k*(Q*Real.exp (2*HS k*κ)*Real.exp (-τ₀*R k)*(2*HS k)*FS k))) := by
    refine ((negl_inv_n hn).mul_coarse hn ((((hj.mul hn hsa).mul hn hj).mul hn (Coarse.const hn Q)).mul hn
      ((Coarse.const hn 2).mul hn hH |>.mul hn hF))).mono ?_
    filter_upwards [npos_eventually hn,hcut] with k hk hs
    have hj0 : 0 ≤ j k := Nat.cast_nonneg _
    have hX : 0 ≤ j k*saS k*j k*Q*(2*HS k*FS k) := by
      have := hsa0 k; have := hH0 k; have := hF0 k; positivity
    have e1 : j k*saS k*(j k*(Q*Real.exp (2*HS k*κ)*Real.exp (-τ₀*R k)*(2*HS k)*FS k))=
        (Real.exp (2*HS k*κ)*Real.exp (-τ₀*R k))*(j k*saS k*j k*Q*(2*HS k*FS k)) := by ring
    rw [e1,abs_of_nonneg (mul_nonneg (by positivity) hX),abs_of_nonneg (by positivity)]
    calc (Real.exp (2*HS k*κ)*Real.exp (-τ₀*R k))*(j k*saS k*j k*Q*(2*HS k*FS k)) ≤
          1/(nS k:ℝ)*(j k*saS k*j k*Q*(2*HS k*FS k)) := mul_le_mul_of_nonneg_right hs hX
      _ = _ := by ring
  have pc : Negl nS (fun k => j k*saS k*(j k*(2*(2*R k+2)*mL k))) :=
    (hmL.mul_coarse hn (((hj.mul hn hsa).mul hn hj).mul hn ((Coarse.const hn 2).mul hn
      (((Coarse.const hn 2).mul hn hR).add hn (Coarse.const hn 2))))).mono
      (Eventually.of_forall fun k => le_of_eq (by congr 1; ring))
  have hBT : Coarse nS (fun k => Bd+TS k^(-2:ℝ)) := by
    refine (Coarse.const hn (Bd+1)).mono (Eventually.of_forall fun k => ?_)
    have h1 : TS k^(-2:ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (hT k) (by norm_num)
    have h0 : 0 ≤ TS k^(-2:ℝ) := Real.rpow_nonneg (by linarith [hT k]) _
    rw [abs_of_nonneg (by linarith),abs_of_nonneg (by linarith)]; linarith
  have pd : Negl nS (fun k => j k*(Bd+TS k^(-2:ℝ))*HS k*JS k) :=
    (hJ.mul_coarse hn ((hj.mul hn hBT).mul hn hH)).mono
      (Eventually.of_forall fun k => le_of_eq (by congr 1; ring))
  refine (((pa.add hn pb).add hn pc).add hn pd).mono (Eventually.of_forall fun k => le_of_eq ?_)
  congr 1
  unfold shiftErr3; rw [hr]; simp only [j,R,mL]; ring

/-- **`locErr3` is negligible along the sequence.** -/
theorem negl_locErr3 (hn : Tendsto nS atTop atTop) {ν : ℝ} (jS : ℕ → ℕ) (hj : Coarse nS (fun k => (jS k:ℝ)))
    {FS JS TS εS δS : ℕ → ℝ} (RS NS : ℕ → ℕ) {K c Q ℓ1 : ℝ} (hQ : 0 ≤ Q)
    (hℓ : 0 ≤ ℓ1) (hε0 : ∀ k,0 ≤ εS k) (hnε : ∀ k,(nS k:ℝ)*εS k^2 ≤ ℓ1)
    (hF0 : ∀ k,0 ≤ FS k) (hF : Coarse nS FS) (hT0 : ∀ k,0 ≤ TS k) (hT : Coarse nS TS)
    (hmL : Negl nS (fun k => layerB ν (εS k) (nS k) (δS k) (jS k) (FS k))) (hJ : Negl nS JS)
    (hR : Coarse nS (fun k => (RS k:ℝ)))
    (hcut : ∀ᶠ k in atTop,Real.exp (TS k*K)*Real.exp (-c*RS k) ≤ 1/nS k)
    (hN : Negl nS (fun k => (12/((NS k:ℝ)+1))^(1/4:ℝ))) :
    Negl nS (fun k => locErr3 ν (εS k) K c Q (TS k) (RS k) (NS k) (jS k) (nS k) (δS k) (FS k) (JS k)) := by
  set Cr := 3*(1/ν^2)/(2*ν)
  have hr : ∀ k,rootShiftC ν (εS k)=Cr*εS k := fun k => by unfold rootShiftC; simp only [Cr]; ring
  set j := fun k => (jS k:ℝ)
  set R := fun k => (RS k:ℝ)
  set mL := fun k => layerB ν (εS k) (nS k) (δS k) (jS k) (FS k)
  set c6 := 6*(1/ν)^7+4*(1/ν)^6
  have hc := Coarse.const (nS:=nS) hn
  have h1T : Coarse nS (fun k => 1+TS k) := (hc 1).add hn hT
  have pa : Negl nS (fun k => FS k*(j k*(6*(TS k*(c6*(Cr*εS k)*(1+TS k)*FS k))))) :=
    ((negl_eps hn hℓ hnε).mul_coarse hn ((((((hF.mul hn hj).mul hn (hc 6)).mul hn hT).mul hn (hc c6)).mul hn
      (hc Cr)).mul hn (h1T.mul hn hF))).mono (Eventually.of_forall fun k => le_of_eq (by congr 1; ring))
  have pb : Negl nS (fun k => FS k*(j k*(6*(TS k*(Q*Real.exp (TS k*K)*(1+TS k)*Real.exp (-c*R k)*FS k))))) := by
    refine ((negl_inv_n hn).mul_coarse hn (((((hF.mul hn hj).mul hn (hc 6)).mul hn hT).mul hn (hc Q)).mul hn
      (h1T.mul hn hF))).mono ?_
    filter_upwards [hcut] with k hs
    have hj0 : 0 ≤ j k := Nat.cast_nonneg _
    have hX : 0 ≤ FS k*j k*6*TS k*Q*((1+TS k)*FS k) := by
      have := hF0 k; have := hT0 k; positivity
    have e1 : FS k*(j k*(6*(TS k*(Q*Real.exp (TS k*K)*(1+TS k)*Real.exp (-c*R k)*FS k))))=
        (Real.exp (TS k*K)*Real.exp (-c*R k))*(FS k*j k*6*TS k*Q*((1+TS k)*FS k)) := by ring
    rw [e1,abs_of_nonneg (mul_nonneg (by positivity) hX),abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right hs hX
  have pc : Negl nS (fun k => FS k*(j k*(6*(TS k*(2*(1/ν)^6*((2*R k+2)*mL k)))))) :=
    (hmL.mul_coarse hn (((((hF.mul hn hj).mul hn (hc 6)).mul hn hT).mul hn (hc (2*(1/ν)^6))).mul hn
      (((hc 2).mul hn hR).add hn (hc 2)))).mono (Eventually.of_forall fun k => le_of_eq (by congr 1; ring))
  -- the cube error
  have hcube : ∀ t : ℕ → ℝ,(∀ k,0 ≤ t k) → Coarse nS t → Negl nS (fun k => cubeErr ν (t k) (NS k)) := by
    intro t ht0 ht
    refine (hN.mul_coarse hn (((hc 2).mul hn ((hc 6).mul hn (((hc (1/ν^2)).mul hn ht).add hn (hc (2/ν^3))))).mul hn
      ((hc (1/ν)).mul hn (hc (4*(1/ν^2)^2))))).mono (Eventually.of_forall fun k => le_of_eq ?_)
    congr 1; unfold cubeErr; rw [abs_of_nonneg (ht0 k)]; ring
  have hcut2 : ∀ t : ℕ → ℝ,(∀ k,0 ≤ t k) → Coarse nS t →
      Negl nS (fun k => cutErrT ν (t k) (NS k) (jS k) (FS k) (JS k)) := by
    intro t ht0 ht
    have hq := hcube t ht0 ht
    have h3 : Coarse nS (fun k => 3/ν+3*t k) := (hc (3/ν)).add hn ((hc 3).mul hn ht)
    have q1 : Negl nS (fun k => j k*((3/ν+3*t k)*cubeErr ν (t k) (NS k)*FS k^2)) :=
      (hq.mul_coarse hn ((hj.mul hn h3).mul hn (hF.pow hn 2))).mono
        (Eventually.of_forall fun k => le_of_eq (by congr 1; ring))
    have q2 : Negl nS (fun k => j k*(2*((3/ν+3*t k)*((1/ν^2)^3+cubeErr ν (t k) (NS k))/(2*ν))*(JS k*FS k))) :=
      (hJ.mul_coarse hn ((((hj.mul hn (hc 2)).mul hn h3).mul hn ((hc ((1/ν^2)^3)).add hn (hq.coarse hn))).mul hn
        ((hc (1/(2*ν))).mul hn hF))).mono (Eventually.of_forall fun k => le_of_eq (by congr 1; ring))
    exact (q1.add hn q2).mono (Eventually.of_forall fun k => le_of_eq (by congr 1; unfold cutErrT; ring))
  have pd := (hcut2 (fun _ => 0) (fun _ => le_rfl) (hc 0)).add hn (hcut2 TS hT0 hT)
  refine (((pa.add hn pb).add hn pc).add hn pd).mono (Eventually.of_forall fun k => le_of_eq ?_)
  congr 1
  unfold locErr3; rw [hr]; simp only [j,R,mL,c6]; ring

end SlabHeat3D
