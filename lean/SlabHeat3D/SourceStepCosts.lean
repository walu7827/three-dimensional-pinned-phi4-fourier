import SlabHeat3D.SourceSchedule
namespace SlabHeat3D
open Finset MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Topology NNReal ComplexConjugate
variable {n M k : ℕ} [NeZero M]
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "γ" => gibbs n M ν g ε

variable (hn : 0<n) {T : ℝ} (ξ : ℝ)

variable (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs

variable (R : ℕ → ℝ) (w : ℝ → ℂ) (K : ComplexSlots (SlabCoord (Site n M)) 2)
local notation "W" => paperWeights R w ξ
local notation "X" => nextLayerX U R W K

local notation "I₀" => incomingRead hν hg he ξ hs R w K T
local notation "M₀" => averageRead hν hg he ξ hs R w K T
local notation "Z₀" => terminalRead hν hg he ξ hs R w K T
local notation "E₀" => remainderRead hν hg he ξ hs R w K T
local notation "A₀" => markIntegral (R 0) w
local notation "D₀" => timeSize (R 0) w
local notation "H₀" => Real.sqrt (T/((n:ℝ)+1))
variable {c C D : ℝ}

/-- The three size-dependent terms on the right of R21 (184), before
multiplying by the preceding powers of ε. The factorial converts the
coefficient norm to the normalized physical norm. -/
def meanCost (c : ℝ) (R : ℕ → ℝ) (d z : ℝ) (j : ℕ) :=
  Real.sqrt (2*(Nat.factorial (2*j+4):ℝ))*
    (layerFactor c (j+1)*laterProduct R j*d*z/Real.sqrt (R j))

def remainderCost (c C ε : ℝ) (R : ℕ → ℝ) (a d z : ℝ) (j : ℕ) :=
  Real.exp (C*((2:ℝ)*(j+1:ℕ)+3)^4)*
    (layerFactor c (j+1)*laterProduct R (j+1)*z)*ε*
    (a+d/Real.sqrt (R j)+ε*d)

def lastCost (c : ℝ) (R : ℕ → ℝ) (d z : ℝ) (k : ℕ) :=
  Real.sqrt (2*(Nat.factorial (2*k+4):ℝ))*(layerFactor c k*(laterProduct R k*(d*z)))

def initialCost (c C ε d z : ℝ) :=
  ε*Real.exp (C*7^4)*(layerFactor c 1*(d*z))

def appellStart (T : ℝ) := sourceRead ν g ε T ξ (energyAppellTensor U γ (X 1))

include hn in
theorem first_read_cost (ht : 0≤T) (control : LayerControl U D c)
    (a : SourceSchedule R w D k) (b : SourceDegreeBudget ν g ε C k) :
    ‖appellStart hν hg he ξ hs R w K T-I₀ 1‖≤H₀*initialCost c C ε D₀ (layerSize K) := by
  have z := incoming_size hν hg he ξ hs R w K control (a.shorten (j:=1) zero_lt_one a.positive)
  rw [later_product_one,one_mul] at z
  have p := appell_read_difference hν hg he hn ξ hs ht (b:=6) (k:=layerPred (1+1))
    (by rw [incoming_degree]) b.gram (b.at_degree he (by have := a.positive; omega))
    (next_layer_symmetric U R W K 1)
  norm_num only [Nat.cast_ofNat,show (6:ℝ)+1=7 by norm_num] at p
  unfold initialCost
  norm_num
  exact p.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left z (by positivity))
    (Real.sqrt_nonneg _))

include hn in
theorem last_read_cost (ht : 0≤T) (control : LayerControl U D c)
    (a : SourceSchedule R w D k) (b : SourceDegreeBudget ν g ε C k) :
    ‖I₀ k‖≤H₀*lastCost c R D₀ (layerSize K) k := by
  have p := physical_read_bound hν hg he hn ξ hs ht (incoming_degree k).le b.full
    (b.at_degree he le_rfl) (next_layer_symmetric U R W K k)
  have e := congrArg Nat.factorial (incoming_degree k)
  rw [e] at p
  exact p.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (incoming_size hν hg he ξ hs R w K control a) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))

include hn in
theorem source_step_costs (ht : 0≤T) (control : LayerControl U D c)
    (a : SourceSchedule R w D k) (b : SourceDegreeBudget ν g ε C k)
    {j : ℕ} (hj : 0<j) (lt : j<k) :
    I₀ j=M₀ j-Z₀ j+(ε:ℂ)*I₀ (j+1)+E₀ j ∧
    ‖M₀ j‖≤H₀*meanCost c R D₀ (layerSize K) j ∧
    ‖E₀ j‖≤H₀*remainderCost c C ε R A₀ D₀ (layerSize K) j := by
  have u := a.shorten (Nat.succ_pos j) lt
  have sm := b.at_degree he (b:=2*j+4) (by omega)
  have s : ε*Real.exp (C*((2:ℝ)*(j+1:ℕ)+3)^4)≤1/10 := by
    rw [show (2:ℝ)*(j+1:ℕ)+3=((2*j+4:ℕ):ℝ)+1 by push_cast; ring]
    exact sm
  obtain ⟨id,err⟩ := layer_source_identity hν hg he hn ξ hs R w K ht control hj u.first
    u.mem u.dur u.mono u.total b.full s
  refine ⟨id,?_,err⟩
  obtain ⟨pr,win⟩ := paper_layer_windows ξ R w hj u.first u.mem u.dur u.mono
  have sym := mean_layer_symmetric hν hg he ξ hs R w K hj pr
    (layer_symmetric U K (Nat.succ_pos j) win)
  have p := physical_read_bound hν hg he hn ξ hs ht (incoming_degree j).le b.full sm sym
  rw [congrArg Nat.factorial (incoming_degree j)] at p
  exact p.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mean_layer_size hν hg he ξ hs R w K control hj u.first u.mem u.dur u.mono u.total)
    (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))

end
end SlabHeat3D
