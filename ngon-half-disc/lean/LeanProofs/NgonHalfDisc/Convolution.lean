import LeanProofs.NgonHalfDisc.Ball
import LeanProofs.NgonHalfDisc.Nonic
noncomputable section
open MeasureTheory Real Set Finset
namespace Ngon.Quad

def conv (n : ℕ) (w : ℕ → ℝ) (f : ℕ → ℝ) (j : ℕ) :=
  ∑ i ∈ range n, w i * f (j+i)

def series (n : ℕ) (h : ℕ → ℝ) (t : ℝ) := ∑ i ∈ range n, h i * t^i

theorem integrate_series (n : ℕ) (h : ℕ → ℝ) :
    (∫ x in ball, series n h (x 0^2) * series n h (x 1^2) * series n h (x 2^2)) =
      let w := fun i => h i * oddProd i
      conv n w (conv n w (conv n w basis)) 0 := by
  let f (a b c : ℕ) (x : Vec 3) := h a*h b*h c*mon a b c x
  have he (x : Vec 3) :
      series n h (x 0^2) * series n h (x 1^2) * series n h (x 2^2) =
      ∑ a ∈ range n, ∑ b ∈ range n, ∑ c ∈ range n, f a b c x := by
    unfold series
    rw [mul_assoc,sum_mul]
    apply sum_congr rfl; intro a _
    rw [sum_mul,mul_sum]
    apply sum_congr rfl; intro b _
    rw [mul_sum,mul_sum]
    apply sum_congr rfl; intro c _
    unfold f mon; ring
  simp_rw [he]
  have hi (a b c : ℕ) : Integrable (f a b c) (volume.restrict ball) :=
    integrable_ball (by unfold f mon; fun_prop)
  rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ fun b _ =>
    integrable_finsetSum _ fun c _ => hi a b c)]
  simp only [conv,mul_sum]
  apply sum_congr rfl; intro a _
  rw [integral_finsetSum _ (fun b _ => integrable_finsetSum _ fun c _ => hi a b c)]
  apply sum_congr rfl; intro b _
  rw [integral_finsetSum _ (fun c _ => hi a b c)]
  apply sum_congr rfl; intro c _
  unfold f
  rw [integral_const_mul,← bm,ball_monomial,zero_add]
  ring

def coeff : ℕ → ℝ
  | 0 => 1
  | 1 => -1/4
  | 2 => 1/96
  | 3 => 1/384
  | 4 => -1/10240
  | 5 => -19/368640
  | 6 => 79/61931520
  | 7 => 55/49545216
  | 8 => -2339/118908518400
  | 9 => -11813/475634073600
  | _ => 0

def W (i : ℕ) := coeff i * oddProd i
lemma PJ_eval : (∫ x in ball, PJ x) = conv 10 W (conv 10 W (conv 10 W basis)) 0 := by
  have e (t : ℝ) : P t = series 10 coeff t := by
    norm_num [P,series,Finset.sum_range_succ,coeff]; ring
  simp only [PJ,e]
  exact integrate_series 10 coeff

lemma integral_err : (∫ x in ball, err x) = eps*3*oddProd 10*basis 10 := by
  have h (a b c : ℕ) : Integrable (mon a b c) (volume.restrict ball) :=
    integrable_ball (by unfold mon; fun_prop)
  have hh : Integrable (fun x => mon 10 0 0 x + mon 0 10 0 x) (volume.restrict ball) :=
    (h 10 0 0).add (h 0 10 0)
  have e (x : Vec 3) : err x = eps*(mon 10 0 0 x + mon 0 10 0 x + mon 0 0 10 x) := by
    simp [err,mon]
  simp_rw [e]
  rw [integral_const_mul,integral_add hh (h _ _ _),integral_add (h _ _ _) (h _ _ _),
    ← bm,← bm,← bm,ball_monomial,ball_monomial,ball_monomial]
  norm_num [oddProd]; ring

theorem good_interval :
    (∫ x in ball, PJ x) ≤ volume.real good ∧
    volume.real good ≤ (∫ x in ball, PJ x) + eps*3*oddProd 10*basis 10 := by
  have h : ∀ᵐ x ∂volume.restrict ball, PJ x ≤ J x ∧ J x ≤ PJ x + err x := by
    filter_upwards [ae_restrict_mem measurable_ball,ae_restrict_of_ae ae_nz] with x hx hz
    exact density_error hx hz
  have hi : Integrable PJ (volume.restrict ball) := integrable_ball (by unfold PJ P; fun_prop)
  have he : Integrable err (volume.restrict ball) := integrable_ball (by unfold err; fun_prop)
  have hm : Measurable J := by unfold J D E; fun_prop
  have hj : Integrable J (volume.restrict ball) := by
    apply (hi.add he).mono' hm.aestronglyMeasurable
    filter_upwards [h] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ J x from Finset.prod_nonneg fun i _ => D_nonneg _)]
    exact hx.2
  rw [jacobian,← integral_err,← integral_add hi he]
  exact ⟨integral_mono_ae hi hj (h.mono fun _ hx => hx.1),
    integral_mono_ae hj (hi.add he) (h.mono fun _ hx => hx.2)⟩
set_option maxHeartbeats 3000000 in
lemma conv_twice (f : ℕ → ℝ) (j : ℕ) : conv 10 W (conv 10 W f) j =
    1*f (j+0) -
    1/2*f (j+1) +
    1/8*f (j+2) +
    1/16*f (j+3) -
    5/128*f (j+4) -
    23/256*f (j+5) +
    53/1024*f (j+6) +
    593/2048*f (j+7) -
    5165/32768*f (j+8) -
    110123/65536*f (j+9) +
    58955233/134217728*f (j+10) -
    8183725/134217728*f (j+11) -
    691339121/8589934592*f (j+12) +
    436607743/17179869184*f (j+13) +
    28811649581/274877906944*f (j+14) -
    1190897851/34359738368*f (j+15) -
    17957115104071/70368744177664*f (j+16) +
    9605310803231/140737488355328*f (j+17) +
    824689235064409/1125899906842624*f (j+18) := by
  norm_num [conv,Finset.sum_range_succ,W,oddProd,coeff,Nat.add_assoc]
  ring
set_option maxHeartbeats 4500000 in
lemma conv_three (f : ℕ → ℝ) : conv 10 W (conv 10 W (conv 10 W f)) 0 =
    1*f 0 -
    3/4*f 1 +
    9/32*f 2 +
    7/128*f 3 -
    165/2048*f 4 -
    957/8192*f 5 +
    7325/65536*f 6 +
    107199/262144*f 7 -
    2917293/8388608*f 8 -
    81985969/33554432*f 9 +
    174665997/134217728*f 10 -
    188692911/536870912*f 11 -
    1669554951/8589934592*f 12 +
    4614930873/34359738368*f 13 +
    78911850555/274877906944*f 14 -
    204235299663/1099511627776*f 15 -
    51104067540867/70368744177664*f 16 +
    114195210863481/281474976710656*f 17 +
    4760650986378925/2251799813685248*f 18 -
    5232632257799661/9007199254740992*f 19 +
    13036045295502801/144115188075855872*f 20 +
    71177250935358425/576460752303423488*f 21 -
    209129362934293659/4611686018427387904*f 22 -
    2976870046905119937/18446744073709551616*f 23 +
    35293283789953560371/590295810358705651712*f 24 +
    768703433429192328639/2361183241434822606848*f 25 -
    827518743829914987279/9444732965739290427392*f 26 -
    23682933113106364209827/37778931862957161709568*f 27 := by
  rw [conv_twice]
  norm_num [conv,Finset.sum_range_succ,W,oddProd,coeff]
  ring
def Qsum (r : ℝ) :=
    4*r^3 -
    3/5*r^5 +
    9/280*r^7 +
    1/1440*r^9 -
    1/10752*r^11 -
    29/2795520*r^13 +
    293/442810368*r^15 +
    11911/83641958400*r^17 -
    972431/152562932121600*r^19 -
    331927/155651250585600*r^21 +
    588101/11909154943795200*r^23 -
    112117/210161557831680000*r^25 -
    556518317/50933073863623311360000*r^27 +
    73252871/281344598484776386560000*r^29 +
    60468851/3368373951514288324608000*r^31 -
    2196078491/6239097815998401148354560000*r^33 -
    2760442259/70206279750920268310118400000*r^35 +
    384495659473/647676332795489781916945612800000*r^37 +
    1573768921117/19840092463524385174066726699008000*r^39 -
    938252153093/1764868185611340771894298568294400000*r^41 +
    920819756693/478332759154782783752200193782579200000*r^43 +
    1809974594669/30995962793229924387142572557111132160000*r^45 -
    3408958269097/7470821801445161262542055949662683136000000*r^47 -
    48525112016971/1464281073083251607458242966133885894656000000*r^49 +
    369654603791/1535472292528507147165465316382845435904000000*r^51 +
    245694432356087/9933682799796778904996720282252281909346304000000*r^53 -
    4243204686383/35060056940459219664694306878537465562398720000000*r^55 -
    364311504200137/23981078947274106250650905904919626444680724480000000*r^57
set_option maxHeartbeats 4500000 in
lemma Qsum_eval : (3/π)*(∫ x in ball, PJ x) = Qsum rad := by
  rw [PJ_eval,conv_three]
  norm_num [basis,oddProd,Qsum]
  have := pi_pos
  field_simp
  ring
end Ngon.Quad
