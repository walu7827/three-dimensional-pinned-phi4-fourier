import SlabHeat3D.MeanRead
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Root" => Matrix S S ℝ
local notation "Mat" => Matrix J J ℂ

variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "K" => physicalHartree n M p zero_le_one a s
open Matrix
local notation "Δ" => gap149 U ν ε
local notation "D" => diagonal (diag Δ)
local notation "B" => sym149 K Δ ε
local notation "Rows" => S → J → ℂ
local notation "P" => native44 U
local notation "castM" => (fun T : Root => fun i j => (T i j:ℂ))
local notation "N" => -(K*Δ*K)
local notation "E" => energyPair44 U ν ε

def rate151 (W L T : Root) (e : ℝ) (A : Mat) (v w : Fin 4) (t : ℝ) (i : S) :=
  deriv (primitive150 W L T e A v w i) t/(e:ℂ)

theorem both151_split (Y T : Rows) (i : S) :
    both151 U B Y T i=(ε:ℂ)⁻¹*both151 U N Y T i-3*both151 U D Y T i := by
  have e (x y : S → ℂ) :
      cPair (castM B) x y=(ε:ℂ)⁻¹*cPair (castM N) x y-3*cPair (castM D) x y := by
    simp only [cPair,sym149,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
      Matrix.neg_apply,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_inv,
      Complex.ofReal_neg,Complex.ofReal_ofNat,mul_sum,←sum_sub_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp only [both151,e]
  ring

theorem rate151_entry (hp : 0<ε) (A : Mat) (v w : Fin 4) (t : ℝ) (X Y : Mat)
    (x : P A t v=chartRows44 U (X*evolutionMatrix U t))
    (y : P A t w=chartRows44 U (Y*evolutionMatrix U t)) (i : S) :
    rate151 U K Δ ε A v w t i=
      (3/(ε:ℂ))*both151 U D (P A t v) (P A t w) i-
      pairBoard44 U t X Y E (.inl i) (.inl i) := by
  have sym (u z : S → ℂ) : cPair (castM B) u z=cPair (castM B) z u := by
    unfold cPair
    rw [sum_comm]
    refine sum_congr rfl fun l _ => sum_congr rfl fun j _ => ?_
    have h : B j l=B l j := congrArg (fun T : Root => T l j) (sym149_transpose p a s)
    simp only [h]
    ring
  rw [rate151,(r17_150 p a s A v w i t).deriv,sym (rowJoin _ _ i)]
  change -both151 U B (P A t v) (P A t w) i/(ε:ℂ)=_
  rw [both151_split p a s,x,y,read151 p a s hp,pairBoard44]
  have e : (ε:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hp.ne'
  field_simp
  ring

theorem diagonal151 (Y T : Rows) (i : S) :
    both151 U D Y T i=∑ l,(Δ l l:ℂ)*exchange44 Y T (cov44 U) i l := by
  simp [both151,cPair,diagonal_apply,apply_ite,ite_mul,exchange44,
    ←sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem small151 {A : Mat} {d t : ℝ} (k : 0≤d) (h : PairBound A d)
    (ht : 0≤t) (v w : Fin 4) :
    siteRMS44 (both151 U D (P A t v) (P A t w))≤
      2*longRows44 ν d^3*(gapCost149 ν*ε^2) := by
  obtain ⟨u,r⟩ := long44_rows p a s k h t ht
  have b := long_rows44_nonneg ν d
  have f := period44_exchange b (u v) (u w) r
  have g := diagonal149 (n:=n) (M:=M) p a s
  have z : ReturnFrame (castM D) (gapCost149 ν*ε^2) := by
    intro y
    simpa only [mul_comm] using (energy_op_action (castM D) y).trans
      (mul_le_mul_of_nonneg_right g (coeff_nonneg _))
  have q := site44_sup (n:=n) (M:=M) ((norm_nonneg _).trans g)
    (v:=fun i => (Δ i i:ℂ)) (fun i => by simpa using (row_frame_pair z).entry i i)
  have j : 0≤2*longRows44 ν d^3 := by positivity
  rw [funext (diagonal151 p a s (P A t v) (P A t w))]
  exact (site44_frame j (return_frame_flip j f) _).trans (mul_le_mul_of_nonneg_left q j)

end
end SlabHeat3D.EulerSum
