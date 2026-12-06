import SlabHeat3D.DampedNormalBoundary
namespace SlabHeat3D
open Complex
noncomputable section

/-- Padded index zero is the left ghost; index one is the first physical site. -/
def leftTransfer (a : ℕ → ℂ) (b : ℂ) : ℕ → ℂ
  | 0 => b
  | 1 => 1
  | k+2 => a k*leftTransfer a b (k+1)-leftTransfer a b k

def transferWronskian (u : ℕ → ℂ) (n k : ℕ) := u (k+2)*u (n-k+1)-u (k+1)*u (n-k)
def transferDenominator (a : ℕ → ℂ) (b : ℂ) (n : ℕ) :=
  leftTransfer a b (n+2)-b*leftTransfer a b (n+1)

theorem transfer_wronskian_constant (a : ℕ → ℂ) (b : ℂ) (n : ℕ)
    (sym : ∀ k,k≤n → a (n-k)=a k) {k : ℕ} (hk : k≤n) :
    transferWronskian (leftTransfer a b) n k=transferDenominator a b n := by
  let u := leftTransfer a b
  have step (r : ℕ) (hr : r<n) : transferWronskian u n (r+1)=transferWronskian u n r := by
    let m := n-(r+1)
    have id : n-r=m+1 := by dsimp [m]; omega
    have nextVal (s : ℕ) : u (s+2)=a s*u (s+1)-u s := leftTransfer.eq_3 ..
    have sh : a m=a (r+1) := sym _ (by omega)
    unfold transferWronskian; rw [id]; change u ((r+1)+2)*u (m+1)-u (r+2)*u m=u (r+2)*u (m+2)-u (r+1)*u (m+1)
    rw [nextVal (r+1),nextVal m,sh]; ring
  have c : ∀ j,j≤n → transferWronskian u n j=transferWronskian u n 0 := by
    intro j; induction j with
    | zero => intro _; rfl
    | succ j ih => intro hj; rw [step j (by omega),ih (by omega)]
  have cn := (c k hk).trans (c n le_rfl).symm
  apply cn.trans; simp [transferWronskian,transferDenominator,u,leftTransfer,mul_comm b]

def reflectedColumn (u : ℕ → ℂ) (n j s : ℕ) :=
  if s≤j+1 then u s*u (n-j+1) else u (j+1)*u (n+2-s)

private theorem reflected_right (u : ℕ → ℂ) {n j s : ℕ} (hj : j≤n) (h : j+1≤s) :
    reflectedColumn u n j s=u (j+1)*u (n+2-s) := by
  unfold reflectedColumn; split
  · rename_i l; have e : s=j+1 := by omega
    rw [e,show n+2-(j+1)=n-j+1 by omega]
  · rfl

/-- The signed jump of the glued left and reflected right solution is exactly
the Wronskian. All boundary values, including coincident faces, are retained. -/
theorem reflected_column_jump (a : ℕ → ℂ) (b : ℂ) {n j k : ℕ} (hj : j≤n) (hk : k≤n)
    (sym : ∀ r,r≤n → a (n-r)=a r) :
    let u := leftTransfer a b
    let c := reflectedColumn u n j
    a k*c (k+1)-c k-c (k+2)=if k=j then transferDenominator a b n else 0 := by
  intro u c
  have left (s : ℕ) (hl : s≤j+1) : c s=u s*u (n-j+1) := if_pos hl
  have right (s : ℕ) (hr : j+1≤s) : c s=u (j+1)*u (n+2-s) := reflected_right u hj hr
  have nextVal (s : ℕ) : u (s+2)=a s*u (s+1)-u s := leftTransfer.eq_3 ..
  rcases lt_trichotomy k j with h|h|h
  · rw [if_neg h.ne,left _ (by omega),left _ (by omega),left _ (by omega),nextVal k]; ring
  · subst k; rw [if_pos rfl,left _ (by omega),left _ (by omega),right _ (by omega),show n+2-(j+2)=n-j by omega,
      ←transfer_wronskian_constant a b n sym hj]
    change _=u (j+2)*u (n-j+1)-u (j+1)*u (n-j); rw [nextVal j]; ring
  · rw [if_neg h.ne',right _ (by omega),right _ (by omega),right _ (by omega)]
    let m := n-k
    have sh : a m=a k := sym k hk
    rw [show n+2-(k+1)=m+1 by dsimp [m]; omega,show n+2-k=m+2 by dsimp [m]; omega,
      show n+2-(k+2)=m by dsimp [m]; omega,nextVal m,sh]; ring

theorem reflected_column_ghosts (a : ℕ → ℂ) (b : ℂ) {n j : ℕ} (hj : j≤n) :
    let u := leftTransfer a b
    let c := reflectedColumn u n j
    c 0=b*c 1 ∧ c (n+2)=b*c (n+1) := by
  intro u c; constructor
  · simp [c,reflectedColumn,u,leftTransfer]
  · rw [show c (n+2)=_ from reflected_right u hj (s:=n+2) (by omega),
      show c (n+1)=_ from reflected_right u hj (s:=n+1) (by omega),Nat.sub_self,
      show n+2-(n+1)=1 by omega]; change u (j+1)*b=b*(u (j+1)*1); ring

end
end SlabHeat3D
