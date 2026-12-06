import SlabHeat3D.SlabLayerWeakForm
import SlabHeat3D.NativePositionCovariance
namespace SlabHeat3D
open Matrix Complex
open scoped BigOperators
noncomputable section
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M

def complexLayerPair (w : Face M → ℂ) (q : Field n M) (l : Fin (n+1)) := ∑ x,w x*(q (l,x):ℂ)

private theorem pair_re (w : Face M → ℂ) (q : Field n M) (l : Fin (n+1)) :
    (complexLayerPair w q l).re=layerPair (fun a => (w a).re) q l := by simp [complexLayerPair,layerPair,Complex.mul_re]

private theorem pair_im (w : Face M → ℂ) (q : Field n M) (l : Fin (n+1)) :
    (complexLayerPair w q l).im=layerPair (fun a => (w a).im) q l := by simp [complexLayerPair,layerPair,Complex.mul_im]

theorem complex_layer_stiffness (ν g ε : ℝ) (v : Fin (n+1) → ℝ) (w : Face M → ℂ) (q : Field n M) (l : Fin (n+1)) :
    complexLayerPair w (hartreeMatrix ν g ε (fun i : I => v i.1) *ᵥ q) l=
      ((ν^2+3*ε*v l:ℝ):ℂ)*complexLayerPair w q l+(g:ℂ)*(freeNormal (complexLayerPair w q) l+
        ((∑ x : Face M,(w (shiftY x)-w x)*((q (l,shiftY x)-q (l,x):ℝ):ℂ))+
          ∑ x : Face M,(w (shiftZ x)-w x)*((q (l,shiftZ x)-q (l,x):ℝ):ℂ))) := by
  apply Complex.ext
  · simpa only [freeNormal,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.re_sum,Complex.sub_re,apply_ite Complex.re,Complex.zero_re,zero_mul,mul_zero,sub_zero,pair_re]
      using layered_hartree_stiffness ν g ε v (fun a => (w a).re) q l
  · simpa only [freeNormal,Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.im_sum,Complex.sub_im,apply_ite Complex.im,Complex.zero_im,zero_mul,mul_zero,add_zero,zero_add,pair_im]
      using layered_hartree_stiffness ν g ε v (fun a => (w a).im) q l

end
end SlabHeat3D
