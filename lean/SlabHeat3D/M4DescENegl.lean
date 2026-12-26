import SlabHeat3D.M4DescUnif

/-!
# M4: the uniform descent error is negligible

The error `E` of `desc_slab_unif`, with both windows at `U_*=n^{1/10000}`, is negligible along the
sequences (`negl_descE`): each of its six parts is one of `negl_newErrS`, `negl_oldBS` (with no
delay part), `negl_insSumS`, `negl_switch_desc`, `negl_switch_ret`, or a coarse factor times
`delay(U_*)\le n^{-1/130000}` (`negl_delay_Ustar`) or `U_*^2/n=n^{-4999/5000}` (`negl_Ustar_sq`).
-/

namespace SlabHeat3D
open Filter Finset EulerSum
noncomputable section

variable {nS : ℕ → ℕ}

theorem negl_Ustar_sq (hn : Tendsto nS atTop atTop) : Negl nS (fun j => Ustar (nS j)^2/nS j) := by
  refine (negl_rpow (nS:=nS) ((4999:ℝ)/5000) (by norm_num)).mono ?_
  filter_upwards [npos_eventually hn] with j h1
  have n0 : (0:ℝ) < nS j := by linarith
  apply le_of_eq; congr 1
  unfold Ustar
  rw [← Real.rpow_natCast,← Real.rpow_mul n0.le,← Real.rpow_sub_one n0.ne']
  norm_num

theorem negl_Ustar_sqrt (hn : Tendsto nS atTop atTop) : Negl nS (fun j => Ustar (nS j)/Real.sqrt (nS j)) := by
  refine (negl_rpow (nS:=nS) ((4999:ℝ)/10000) (by norm_num)).mono ?_
  filter_upwards [npos_eventually hn] with j h1
  have n0 : (0:ℝ) < nS j := by linarith
  apply le_of_eq; congr 1
  unfold Ustar
  rw [Real.sqrt_eq_rpow,← Real.rpow_sub n0]
  norm_num

theorem negl_Ustar_sq_sqrt (hn : Tendsto nS atTop atTop) :
    Negl nS (fun j => Ustar (nS j)^2/Real.sqrt (nS j)) := by
  refine (negl_rpow (nS:=nS) ((4998:ℝ)/10000) (by norm_num)).mono ?_
  filter_upwards [npos_eventually hn] with j h1
  have n0 : (0:ℝ) < nS j := by linarith
  apply le_of_eq; congr 1
  unfold Ustar
  rw [Real.sqrt_eq_rpow,← Real.rpow_natCast,← Real.rpow_mul n0.le,← Real.rpow_sub n0]
  norm_num

theorem negl_delay_Ustar (hn : Tendsto nS atTop atTop) : Negl nS (fun j => delay193 (Ustar (nS j))) := by
  refine (negl_rpow (nS:=nS) ((1:ℝ)/130000) (by norm_num)).mono ?_
  filter_upwards [npos_eventually hn] with j h1
  have n0 : (0:ℝ) < nS j := by linarith
  have up : 0 < Ustar (nS j) := Real.rpow_pos_of_pos n0 _
  rw [abs_of_nonneg (delay193_pos up.le).le,abs_of_nonneg (by positivity)]
  have a : (1+Ustar (nS j))^(-((1:ℝ)/13)) ≤ (Ustar (nS j))^(-((1:ℝ)/13)) :=
    Real.rpow_le_rpow_of_nonpos up (by linarith) (by norm_num)
  have b : (Ustar (nS j))^(-((1:ℝ)/13)) = (nS j:ℝ)^(-((1:ℝ)/130000)) := by
    unfold Ustar; rw [← Real.rpow_mul n0.le]; norm_num
  unfold delay193; linarith

theorem retGK_mono_a (i : ℕ) {a a' σ δ : ℝ} (ha : 0 ≤ a) (haa : a ≤ a') (hσ : 0 ≤ σ) (hδ : 0 ≤ δ) :
    retGK i a σ δ ≤ retGK i a' σ δ := by
  unfold retGK
  have h2 : a^2 ≤ a'^2 := pow_le_pow_left₀ ha haa 2
  have hm : max σ ((a^2*σ)^3) ≤ max σ ((a'^2*σ)^3) :=
    max_le_max le_rfl (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right h2 hσ) 3)
  have : 0 ≤ max σ ((a^2*σ)^3) := le_max_of_le_left hσ
  have : (a^2*σ)^2 ≤ (a'^2*σ)^2 := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right h2 hσ) 2
  gcongr

/-- **The uniform descent error is negligible.** -/
theorem negl_descE (hn : Tendsto nS atTop atTop) (ν : ℝ) (iS lS : ℕ → ℕ) {A σ Cs μs a0 : ℝ} (hσ : 0 ≤ σ)
    (ha0 : 0 ≤ a0) (hk : ∀ᶠ j in atTop,(iS j:ℝ)+4 ≤ A*((mStar (nS j):ℝ)+1)) (hi : Coarse nS (fun j => (iS j:ℝ)))
    (Cl κ μ : ℝ) (hCl : 0 ≤ Cl) (hμ : 0<μ)
    (b0S sS BS ZsS ZdS CdS KdS C0S CS RS SaS εS δS KδS Zs1S aS XS AS KS : ℕ → ℝ) (g0S : ℕ → ℝ → ℝ)
    (XbS AaS KrS : ℕ → ℕ → ℝ)
    (hb0 : ∀ j,0 ≤ b0S j) (hb : Coarse nS b0S) (hs : Coarse nS sS) (hB0 : ∀ j,0 ≤ BS j) (hB : Coarse nS BS)
    (he : Coarse nS (fun j => Real.exp (b0S j*BS j)))
    (hZs0 : ∀ j,0 ≤ ZsS j) (hZs : Coarse nS ZsS) (hZd : Coarse nS ZdS)
    (hKd : Coarse nS KdS) (hCd0 : ∀ j,0 ≤ CdS j) (hCd : ∀ j,CdS j ≤ KdS j*(nS j:ℝ)^(-((1:ℝ)/2)))
    (hC0 : Coarse nS C0S)
    (htail : Negl nS (fun j => ∫ t in Ustar (nS j)..nS j*BS j,g0S j t))
    (hhead : Coarse nS (fun j => ∫ t in (0)..Ustar (nS j),g0S j t))
    (hCp : ∀ j,0<CS j) (hC : Coarse nS CS)
    (hR0 : ∀ j,0 ≤ RS j) (hR : ∀ᶠ j in atTop,RS j ≤ (nS j:ℝ)^((1:ℝ)/20))
    (hUl : Negl nS (fun j => Ustar (nS j)*(Cl*Real.exp (Ustar (nS j)*κ)*Real.exp (-(μ*RS j/2)))))
    (hX : Coarse nS XS) (hXf : ∀ j l',0 ≤ XbS j l' ∧ XbS j l' ≤ XS j)
    (hAf : ∀ j l',0 ≤ AaS j l' ∧ AaS j l' ≤ AS j) (hA : Negl nS (fun j => AS j*(nS j:ℝ)^((9:ℝ)/20)))
    (hK : Coarse nS (fun j => KS j/Real.sqrt (nS j))) (hKf : ∀ j l',0 ≤ KrS j l' ∧ KrS j l' ≤ KS j)
    (hSa : ∀ j,0 ≤ SaS j) (hW : Coarse nS (fun j => (lS j:ℝ)*(1+((2*iS j+3+3:ℕ):ℝ)*SaS j)^(lS j)))
    (hε : Negl nS εS) (hKδ : Coarse nS KδS) (hδ0 : ∀ j,0 ≤ δS j) (hδ : ∀ j,δS j ≤ KδS j/nS j)
    (hZ1 : Coarse nS Zs1S) (haS : ∀ j,0 ≤ aS j ∧ aS j ≤ a0) :
    Negl nS (fun j =>
      (newErrS (nS j) (iS j) (b0S j) (sS j) (BS j) (Ustar (nS j)) (ZsS j) (ZdS j) (CdS j) (C0S j) (g0S j) σ+
      |b0S j| *(wS σ Cs μs (2*iS j+3)*(oldB ν (nS j) (2*iS j+3) (CS j) (RS j) (Ustar (nS j)) Cl κ μ 0 (AaS j (lS j)) (BS j)+
        ((((2*iS j+3+3).factorial:ℝ)/((2*iS j+3+1).factorial:ℝ))*(((2*iS j+3:ℕ):ℝ)+1)^2)*
        (√(physRowConst ν)*(√(physRowConst ν^3)*EulerSum.mixedCost44 ν (CS j)*
          (13*(XbS j (lS j)*delay193 (Ustar (nS j))+Ustar (nS j)/nS j*KrS j (lS j)))))))+
      ∑ m ∈ range (lS j),|b0S j| *Real.exp (b0S j*BS j)*
        (wS σ Cs μs (2*iS j+3)*insB ν (nS j) (2*iS j+3) (m+1) (SaS j) (CS j) (b0S j/nS j) (XbS j (lS j-(m+1)))
          (nS j*BS j) (AaS j (lS j-(m+1))) (BS j))+
      |b0S j| *(Ustar (nS j)^2/nS j)*(6*((2*iS j+4:ℕ)*(σ^(2*iS j+4-1)*C0S j)))*KrS j (lS j))+
      |(nS j:ℝ)*εS j| *(((2*iS j+3+3).factorial/(2*iS j+3+1).factorial)*raiseCost ν (2*iS j+3)*
        ((2*iS j+3+3:ℕ)*δS j*σ^(2*iS j+3+3-1)*Zs1S j))+
      |b0S j| *(Ustar (nS j)*retGK (iS j) (aS j) σ (δS j))*XbS j (lS j)) := by
  have hd : Coarse nS (fun j => ((2*iS j+3:ℕ):ℝ)) :=
    ((hi.mul hn (Coarse.const hn 2)).add hn (Coarse.const hn 3)).mono
      (Eventually.of_forall fun j => le_of_eq (by push_cast; ring_nf))
  have hj4 : Coarse nS (fun j => ((2*iS j+4:ℕ):ℝ)) :=
    ((hi.mul hn (Coarse.const hn 2)).add hn (Coarse.const hn 4)).mono
      (Eventually.of_forall fun j => le_of_eq (by push_cast; ring_nf))
  have cX : ∀ {F G : ℕ → ℝ},Coarse nS G → (∀ j,0 ≤ F j ∧ F j ≤ G j) → Coarse nS F := fun hG hF =>
    hG.mono (Eventually.of_forall fun j => by
      rw [abs_of_nonneg (hF j).1,abs_of_nonneg ((hF j).1.trans (hF j).2)]; exact (hF j).2)
  have hXl : Coarse nS (fun j => XbS j (lS j)) := cX hX (fun j => hXf j (lS j))
  have hKl : Coarse nS (fun j => KrS j (lS j)/Real.sqrt (nS j)) := cX hK (fun j => ⟨div_nonneg (hKf j (lS j)).1
    (Real.sqrt_nonneg _),div_le_div_of_nonneg_right (hKf j (lS j)).2 (Real.sqrt_nonneg _)⟩)
  have sqn : ∀ᶠ j in atTop,Real.sqrt (nS j)*Real.sqrt (nS j)=nS j := Eventually.of_forall fun j =>
    Real.mul_self_sqrt (Nat.cast_nonneg _)
  have sqp : ∀ᶠ j in atTop,0<Real.sqrt (nS j) := by
    filter_upwards [npos_eventually hn] with j h1; exact Real.sqrt_pos.2 (by linarith)
  have hAl : Negl nS (fun j => AaS j (lS j)*(nS j:ℝ)^((9:ℝ)/20)) := hA.mono (Eventually.of_forall fun j => by
    have := (hAf j (lS j)).1; have := (hAf j (lS j)).2
    have : (0:ℝ) ≤ (nS j:ℝ)^((9:ℝ)/20) := by positivity
    rw [abs_of_nonneg (by positivity),abs_of_nonneg (by nlinarith)]
    exact mul_le_mul_of_nonneg_right (hAf j (lS j)).2 this)
  have hU0 : ∀ j,0 ≤ Ustar (nS j) := fun j => Ustar_nonneg _
  have hdel := negl_delay_Ustar hn
  obtain ⟨c1,c2,hTn⟩ := negl_cut_inputs hn KdS CdS hKd hCd0 hCd
  -- the six parts
  have n1 := negl_newErrS hn iS hσ hk b0S sS BS (fun j => Ustar (nS j)) ZsS ZdS CdS C0S g0S hi hb hs hZs0 hZs hZd hC0
    c1 c2 htail hhead hTn
  have na := negl_oldBS hn ν CS RS (fun j => Ustar (nS j)) (fun _ => 0) (fun j => AaS j (lS j)) BS b0S iS
    (cS:=σ) (Cs:=Cs) (μs:=μs) hk Cl κ μ hd hCp hC (Coarse.const hn 0) hB0 hB hb hCl hμ hU0 (fun _ => le_rfl)
    (fun j => (hAf j (lS j)).1) hAl hR0 hR hUl hdel
  have hP := physRowConst_nonneg ν
  have nb0 : Negl nS (fun j => XbS j (lS j)*delay193 (Ustar (nS j))+Ustar (nS j)/nS j*KrS j (lS j)) :=
    ((hdel.mul_coarse hn hXl).mono (Eventually.of_forall fun j => le_of_eq (by ring_nf))).add hn
      (((negl_Ustar_sqrt hn).mul_coarse hn hKl).mono (by
        filter_upwards [sqn,sqp] with j h1 h2
        refine le_of_eq (congrArg abs ?_)
        rw [div_mul_div_comm,h1]; ring))
  have nb := nb0.mul_coarse hn (((((hb.mono (Eventually.of_forall fun j => by rw [abs_abs])).mul hn
    (coarse_wS hn iS (cS:=σ) (Cs:=Cs) (μs:=μs) hk)).mul hn (coarse_degPoly hn hd)).mul hn
    (Coarse.const hn (√(physRowConst ν)*√(physRowConst ν^3)*13))).mul hn (coarse_mixed hn ν hCp hC))
  have n2 : Negl nS (fun j => |b0S j| *(wS σ Cs μs (2*iS j+3)*(oldB ν (nS j) (2*iS j+3) (CS j) (RS j) (Ustar (nS j)) Cl κ μ 0
      (AaS j (lS j)) (BS j)+((((2*iS j+3+3).factorial:ℝ)/((2*iS j+3+1).factorial:ℝ))*(((2*iS j+3:ℕ):ℝ)+1)^2)*
        (√(physRowConst ν)*(√(physRowConst ν^3)*EulerSum.mixedCost44 ν (CS j)*
          (13*(XbS j (lS j)*delay193 (Ustar (nS j))+Ustar (nS j)/nS j*KrS j (lS j)))))))) :=
    (na.add hn nb).mono (Eventually.of_forall fun j => le_of_eq (congrArg abs (by ring)))
  have n3 := negl_insSumS hn ν CS BS b0S XS AS SaS BS iS lS (cS:=σ) (Cs:=Cs) (μs:=μs) hk XbS AaS hd hCp hC hB0 hB
    hb0 hb he hX hXf hAf hA hSa hW hB0 (fun _ => le_rfl)
  have hw4 : Coarse nS (fun j => σ^(2*iS j+4-1)) :=
    (coarse_wpow hn iS hσ 3 hk).mono (Eventually.of_forall fun j => le_of_eq (by congr 2))
  have n4 : Negl nS (fun j => |b0S j| *(Ustar (nS j)^2/nS j)*(6*((2*iS j+4:ℕ)*(σ^(2*iS j+4-1)*C0S j)))*KrS j (lS j)) :=
    ((negl_Ustar_sq_sqrt hn).mul_coarse hn (((((hb.mono (Eventually.of_forall fun j => by rw [abs_abs])).mul hn
      (Coarse.const hn 6)).mul hn hj4).mul hn (hw4.mul hn hC0)).mul hn hKl)).mono (by
        filter_upwards [sqn,sqp] with j h1 h2
        refine le_of_eq (congrArg abs ?_)
        have h3 : (nS j:ℝ)=Real.sqrt (nS j)^2 := by rw [sq,h1]
        rw [h3]; field_simp; rw [Real.sqrt_sq (Real.sqrt_nonneg _)]; ring)
  have n5 := negl_switch_desc hn ν iS hσ hk hi εS δS KδS Zs1S hε hKδ hZ1 hδ0 hδ
  have n6' := negl_switch_ret hn iS ha0 hσ hk hi b0S δS KδS (fun j => XbS j (lS j)) hb hKδ hXl hδ0 hδ
  have n6 : Negl nS (fun j => |b0S j| *(Ustar (nS j)*retGK (iS j) (aS j) σ (δS j))*XbS j (lS j)) := by
    refine n6'.mono (Eventually.of_forall fun j => ?_)
    have x0 := (hXf j (lS j)).1
    have r1 := retGK_nonneg (iS j) (haS j).1 hσ (hδ0 j)
    have r2 := retGK_mono_a (iS j) (δ:=δS j) (haS j).1 (haS j).2 hσ (hδ0 j)
    have := hU0 j
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (mul_nonneg this r1)) x0),
      abs_of_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (mul_nonneg this (r1.trans r2))) x0)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left r2 this) (abs_nonneg _)) x0
  exact ((((n1.add hn n2).add hn n3).add hn n4).add hn n5).add hn n6

end
end SlabHeat3D
