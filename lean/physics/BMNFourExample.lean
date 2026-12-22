import math.BMNFourExample
import physics.BMNFourMatch

/-!
# Exact five-letter spectrum and a numerical coefficient test
-/
namespace Theory.PlaneWave.FourLoop
noncomputable section
set_option autoImplicit false

open Matrix ThreeLoop Filter Topology

theorem five_prediction :
    Tendsto (fun g => ((BES.level 3 1 g - 2) -
      (8*(factor 3*g) - 24*(factor 3*g)^2 + 136*(factor 3*g)^3))/(factor 3*g)^4)
      (𝓝[>] 0) (𝓝 (-920-128*BES.zetaSum 3)) := by
  have a := (match_iff (by decide) (by decide) (by decide) (five_path dressingValue 0)
    (x := BES.root 3 1) (by
      filter_upwards [self_mem_nhdsWithin] with g hg
      exact BES.root_solves (by decide) (by decide) (show 0 < g from hg).le)).mpr rfl
  have v := ((a.neg).div_const (factor 3^4)).const_add (-920-128*BES.zetaSum 3)
  rw [neg_zero,zero_div,add_zero] at v
  have p := factor_pos (show 0 < 3 by decide)
  apply v.congr'
  filter_upwards [self_mem_nhdsWithin] with g hg
  change 0 < g at hg
  rw [energy5,dressingValue,BES.level]
  field_simp
  ring

end
end Theory.PlaneWave.FourLoop
