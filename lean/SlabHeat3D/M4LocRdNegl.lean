import SlabHeat3D.M4LocRd
import SlabHeat3D.M4EndNegl

/-!
# M4: the negligible part of the read localization error

`negl_locRdA`: along the sequence the part `locRdA` of `loc_rd_slab` is negligible when the size `F`,
the degree, the row radius `R`, the cut `T`, `H` and `∑|a|` are coarse, `nε²` is bounded, the layer
readings and the periodic generator of the coarse tensors are negligible (`negl_layerB`, `negl_cper`),
the cube cut is large (`negl_cubeCut`) and `R` beats the four exponential factors. Every term has
exactly one negligible factor: `ε`, the layer readings, the periodic generator, `n^{-1/2}`, the cube
error or one of the exponential cuts (`negl_cut_mul`).
-/

namespace SlabHeat3D
open Filter Topology Finset
noncomputable section

variable {nS : ℕ → ℕ}

/-- A coarse factor times an exponential cut below `1/n` is negligible. -/
theorem negl_cut_mul (hn : Tendsto nS atTop atTop) {E W : ℕ → ℝ} (hE0 : ∀ k,0 ≤ E k)
    (hcut : ∀ᶠ k in atTop,E k ≤ 1/(nS k:ℝ)) (hW : Coarse nS W) : Negl nS (fun k => E k*W k) := by
  refine ((negl_inv_n hn).mul_coarse hn hW).mono ?_
  filter_upwards [hcut] with k hk
  rw [abs_mul,abs_mul,abs_of_nonneg (hE0 k),abs_of_nonneg (by positivity : (0:ℝ) ≤ 1/(nS k:ℝ))]
  exact mul_le_mul_of_nonneg_right hk (abs_nonneg _)

set_option maxHeartbeats 4000000 in
/-- **`locRdA` is negligible along the sequence.** -/
theorem negl_locRdA (hn : Tendsto nS atTop atTop) {ν : ℝ} (hν : 0<ν) (jS : ℕ → ℕ) (hj : Coarse nS (fun k => (jS k:ℝ)))
    {saS HS FS TS εS : ℕ → ℝ} (RS NS : ℕ → ℕ) {κ τ₀ Q A1 A2 Qk ck K c' Q' CH κ' τ cE cF Ac Bd ℓ1 : ℝ}
    (hκ : 0 ≤ κ) (hQ : 0 ≤ Q) (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2) (hQk : 0 ≤ Qk) (hK : 0 ≤ K) (hQ' : 0 ≤ Q')
    (hCH : 0 ≤ CH) (hκ' : 0 ≤ κ') (hcE : 0 ≤ cE) (hcF : 0 ≤ cF) (hAc : 0 ≤ Ac) (hBd : 0 ≤ Bd)
    (hℓ : 0 ≤ ℓ1) (hε0 : ∀ k,0 ≤ εS k) (hnε : ∀ k,(nS k:ℝ)*εS k^2 ≤ ℓ1)
    (hsa0 : ∀ k,0 ≤ saS k) (hsa : Coarse nS saS) (hH0 : ∀ k,0 ≤ HS k) (hH : Coarse nS HS)
    (hF0 : ∀ k,0 ≤ FS k) (hF : Coarse nS FS) (hT1 : ∀ k,1 ≤ TS k) (hT : Coarse nS TS)
    (hR : Coarse nS (fun k => (RS k:ℝ)))
    (c1 : ∀ᶠ k in atTop,Real.exp (2*HS k*κ)*Real.exp (-τ₀*RS k) ≤ 1/nS k)
    (c2 : ∀ᶠ k in atTop,Real.exp (TS k*K)*Real.exp (-c'*RS k) ≤ 1/nS k)
    (c3 : ∀ᶠ k in atTop,Real.exp (4*TS k*κ')*Real.exp (-τ*RS k) ≤ 1/nS k)
    (c4 : ∀ᶠ k in atTop,Real.exp (-ck*RS k) ≤ 1/nS k)
    (hN : Negl nS (fun k => (12/((NS k:ℝ)+1))^(1/4:ℝ))) :
    Negl nS (fun k => locRdA ν (εS k) (TS k) (RS k) (NS k) (jS k) (nS k) (HS k) (saS k) Bd (FS k)
      (cperB ν (nS k) (jS k) (εS k) Ac (FS k)) (layerB ν (εS k) (nS k) ((nS k:ℝ)^(-(1/8:ℝ))) (jS k) (FS k))
      κ τ₀ Q A1 A2 Qk ck K c' Q' CH κ' τ cE cF) := by
  set Cr := 3*(1/ν^2)/(2*ν)
  have hr : ∀ k,rootShiftC ν (εS k)=Cr*εS k := fun k => by unfold rootShiftC; simp only [Cr]; ring
  have hc := Coarse.const (nS:=nS) hn
  set j := fun k => (jS k:ℝ)
  set R := fun k => (RS k:ℝ)
  set mL := fun k => layerB ν (εS k) (nS k) ((nS k:ℝ)^(-(1/8:ℝ))) (jS k) (FS k) with hmLd
  set Jb := fun k => cperB ν (nS k) (jS k) (εS k) Ac (FS k) with hJbd
  set cu := fun k => cubeErr ν (TS k) (NS k) with hcud
  set G := fun k => (3/ν+3*TS k)*((1/ν^2)^3+cu k)/(2*ν) with hGd
  set c6 := 6*(1/ν)^7+4*(1/ν)^6
  have hmL : Negl nS mL := negl_layerB hn hν jS hℓ hε0 hnε hF0 hF hj
  have hJ : Negl nS Jb := (negl_cper hn hν (FS:=FS) jS (A:=Ac) hℓ hε0 hnε hF0 hF hj).mono
    (Eventually.of_forall fun k => le_of_eq (by simp only [Jb]; unfold cperB; rfl))
  have hεN : Negl nS εS := negl_eps hn hℓ hnε
  have hcu : Negl nS cu := by
    refine (hN.mul_coarse hn (((hc 2).mul hn ((hc 6).mul hn (((hc (1/ν^2)).mul hn hT).add hn (hc (2/ν^3))))).mul hn
      ((hc (1/ν)).mul hn (hc (4*(1/ν^2)^2))))).mono (Eventually.of_forall fun k => le_of_eq ?_)
    congr 1; simp only [cu]; unfold cubeErr; rw [abs_of_nonneg (by linarith [hT1 k])]; ring
  have hG : Coarse nS G := (((hc (3/ν)).add hn ((hc 3).mul hn hT)).mul hn ((hc ((1/ν^2)^3)).add hn (hcu.coarse hn))).mul hn
    (hc (1/(2*ν))) |>.mono (Eventually.of_forall fun k => le_of_eq (by simp only [G]; ring_nf))
  have h1T : Coarse nS (fun k => 1+TS k) := (hc 1).add hn hT
  have hR2 : Coarse nS (fun k => 2*R k+2) := ((hc 2).mul hn hR).add hn (hc 2)
  -- the groups
  have pA := negl_shiftErr3 hn (ν:=ν) jS hj (saS:=saS) (HS:=HS) (FS:=FS) (JS:=Jb) (TS:=TS)
    (δS:=fun k => (nS k:ℝ)^(-(1/8:ℝ))) RS (Q:=Q) (κ:=κ) (τ₀:=τ₀) hQ hBd hℓ hε0 hnε hsa0 hsa hH0 hH hF0 hF
    hmL hJ hT1 hR c1
  have pε : Negl nS (fun k => εS k*(j k*(G k*(Cr*FS k))+j k*(Cr*(G k*FS k))+
      j k*(6*(TS k*(c6*Cr*(1+TS k)*FS k)))+j k*(6*(A1*Cr*FS k)))) :=
    hεN.mul_coarse hn (((((hj.mul hn (hG.mul hn ((hc Cr).mul hn hF))).add hn (hj.mul hn ((hc Cr).mul hn (hG.mul hn hF)))).add hn
      (hj.mul hn ((hc 6).mul hn (hT.mul hn ((((hc c6).mul hn (hc Cr)).mul hn h1T).mul hn hF))))).add hn
      (hj.mul hn ((hc 6).mul hn (((hc A1).mul hn (hc Cr)).mul hn hF)))))
  have pm : Negl nS (fun k => mL k*(j k*(G k*((2*R k+2)*cF))+j k*((2*R k+2)*(cF*G k))+
      j k*(6*(TS k*(2*(1/ν)^6*(2*R k+2))))+j k*(6*(A2*(2*R k+2))))) :=
    hmL.mul_coarse hn ((((hj.mul hn (hG.mul hn (hR2.mul hn (hc cF)))).add hn (hj.mul hn (hR2.mul hn ((hc cF).mul hn hG)))).add hn
      (hj.mul hn ((hc 6).mul hn (hT.mul hn ((hc (2*(1/ν)^6)).mul hn hR2))))).add hn (hj.mul hn ((hc 6).mul hn ((hc A2).mul hn hR2))))
  have pJ : Negl nS (fun k => Jb k*(j k*G k+j k*G k)) :=
    hJ.mul_coarse hn ((hj.mul hn hG).add hn (hj.mul hn hG))
  have ps : Negl nS (fun k => 1/Real.sqrt (nS k)*(j k*(G k*FS k))) :=
    (negl_inv_sqrt hn).mul_coarse hn (hj.mul hn (hG.mul hn hF))
  have pc : Negl nS (fun k => cu k*(j k*((3/ν+3*TS k)*FS k))) :=
    hcu.mul_coarse hn (hj.mul hn (((hc (3/ν)).add hn ((hc 3).mul hn hT)).mul hn hF))
  have hRnn : ∀ k,0 ≤ R k := fun k => Nat.cast_nonneg _
  have e5 : ∀ᶠ k in atTop,Real.exp (-τ*RS k) ≤ 1/nS k := by
    filter_upwards [c3] with k hk
    refine le_trans ?_ hk
    exact le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_exp (by have := hT1 k; positivity))
  have p1 : Negl nS (fun k => Real.exp (-τ*RS k)*(j k*(G k*(cE*FS k)))) :=
    negl_cut_mul hn (fun k => (Real.exp_pos _).le) e5 (hj.mul hn (hG.mul hn ((hc cE).mul hn hF)))
  have p2 : Negl nS (fun k => (Real.exp (4*TS k*κ')*Real.exp (-τ*RS k))*(j k*(cE*(CH*(1+TS k))*FS k))) :=
    negl_cut_mul hn (fun k => by positivity) c3 (hj.mul hn ((((hc cE).mul hn ((hc CH).mul hn h1T))).mul hn hF))
  have p3 : Negl nS (fun k => (Real.exp (TS k*K)*Real.exp (-c'*RS k))*(j k*(6*(TS k*(Q'*(1+TS k)*FS k))))) :=
    negl_cut_mul hn (fun k => by positivity) c2 (hj.mul hn ((hc 6).mul hn (hT.mul hn (((hc Q').mul hn h1T).mul hn hF))))
  have p4 : Negl nS (fun k => Real.exp (-ck*RS k)*(j k*(6*(Qk*FS k)))) :=
    negl_cut_mul hn (fun k => (Real.exp_pos _).le) c4 (hj.mul hn ((hc 6).mul hn ((hc Qk).mul hn hF)))
  refine ((((((((((pA.add hn pε).add hn pm).add hn pJ).add hn ps).add hn pc).add hn p1).add hn p2).add hn p3).add hn
    p4)).mono (Eventually.of_forall fun k => le_of_eq ?_)
  congr 1
  unfold locRdA shiftErr3
  simp only [hr,j,R,mL,Jb,G,cu,c6]
  ring

end
end SlabHeat3D
