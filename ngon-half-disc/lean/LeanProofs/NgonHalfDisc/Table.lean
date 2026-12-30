import LeanProofs.NgonHalfDisc.Tangent
noncomputable section
namespace Ngon
set_option maxHeartbeats 1000000

theorem p5_interval : 0.2713115303 < p 5 ∧ p 5 < 0.4900493176 := by
  apply interval_rule 3 (z := 0.51) <;>
    norm_num [minStrong,charge,tightMoment,avgMajor,ca,cb,cc,gain,gainAvg,tilted,xp,den,
      Finset.sum_range_succ,Nat.factorial,Nat.choose]

theorem p6_interval : 0.5309677499 < p 6 ∧ p 6 < 0.6881684306 := by
  apply interval_rule 4 (z := 0.52) <;>
    norm_num [minStrong,charge,tightMoment,avgMajor,ca,cb,cc,gain,gainAvg,tilted,xp,den,
      Finset.sum_range_succ,Nat.factorial,Nat.choose]

theorem p7_interval : 0.7219181640 < p 7 ∧ p 7 < 0.8205248419 := by
  apply interval_rule 5 (z := 0.52) <;>
    norm_num [minStrong,charge,tightMoment,avgMajor,ca,cb,cc,gain,gainAvg,tilted,xp,den,
      Finset.sum_range_succ,Nat.factorial,Nat.choose]

theorem p8_interval : 0.8431601794 < p 8 ∧ p 8 < 0.9002245609 := by
  apply interval_rule 6 (z := 0.52) <;>
    norm_num [minStrong,charge,tightMoment,avgMajor,ca,cb,cc,gain,gainAvg,tilted,xp,den,
      Finset.sum_range_succ,Nat.factorial,Nat.choose]

theorem p9_interval : 0.9142956487 < p 9 ∧ p 9 < 0.9456287436 := by
  apply interval_rule 7 (z := 0.52) <;>
    norm_num [minStrong,charge,tightMoment,avgMajor,ca,cb,cc,gain,gainAvg,tilted,xp,den,
      Finset.sum_range_succ,Nat.factorial,Nat.choose]

theorem p10_interval : 0.9540916016 < p 10 ∧ p 10 < 0.9707228147 := by
  apply interval_rule 8 (z := 0.52) <;>
    norm_num [minStrong,charge,tightMoment,avgMajor,ca,cb,cc,gain,gainAvg,tilted,xp,den,
      Finset.sum_range_succ,Nat.factorial,Nat.choose]

theorem p11_interval : 0.9757103212 < p 11 ∧ p 11 < 0.9843551596 := by
  apply interval_rule 9 (z := 0.52) <;>
    norm_num [minStrong,charge,tightMoment,avgMajor,ca,cb,cc,gain,gainAvg,tilted,xp,den,
      Finset.sum_range_succ,Nat.factorial,Nat.choose]

theorem p12_interval : 0.9872431486 < p 12 ∧ p 12 < 0.9916843015 := by
  apply interval_rule 10 (z := 0.52) <;>
    norm_num [minStrong,charge,tightMoment,avgMajor,ca,cb,cc,gain,gainAvg,tilted,xp,den,
      Finset.sum_range_succ,Nat.factorial,Nat.choose]

theorem p13_interval : 0.9933279520 < p 13 ∧ p 13 < 0.9955978170 := by
  apply interval_rule 11 (z := 0.52) <;>
    norm_num [minStrong,charge,tightMoment,avgMajor,ca,cb,cc,gain,gainAvg,tilted,xp,den,
      Finset.sum_range_succ,Nat.factorial,Nat.choose]

theorem p14_interval : 0.9965176014 < p 14 ∧ p 14 < 0.9976772339 := by
  apply interval_rule 12 (z := 0.52) <;>
    norm_num [minStrong,charge,tightMoment,avgMajor,ca,cb,cc,gain,gainAvg,tilted,xp,den,
      Finset.sum_range_succ,Nat.factorial,Nat.choose]

theorem p15_interval : 0.9981836859 < p 15 ∧ p 15 < 0.9987778665 := by
  apply interval_rule 13 (z := 0.52) <;>
    norm_num [minStrong,charge,tightMoment,avgMajor,ca,cb,cc,gain,gainAvg,tilted,xp,den,
      Finset.sum_range_succ,Nat.factorial,Nat.choose]

theorem p16_interval : 0.9990524949 < p 16 ∧ p 16 < 0.9993585651 := by
  apply interval_rule 14 (z := 0.52) <;>
    norm_num [minStrong,charge,tightMoment,avgMajor,ca,cb,cc,gain,gainAvg,tilted,xp,den,
      Finset.sum_range_succ,Nat.factorial,Nat.choose]

theorem p17_interval : 0.9995053729 < p 17 ∧ p 17 < 0.9996640945 := by
  apply interval_rule 15 (z := 0.51) <;>
    norm_num [minStrong,charge,tightMoment,avgMajor,ca,cb,cc,gain,gainAvg,tilted,xp,den,
      Finset.sum_range_succ,Nat.factorial,Nat.choose]

theorem p18_interval : 0.9997414861 < p 18 ∧ p 18 < 0.9998244500 := by
  apply interval_rule 16 (z := 0.51) <;>
    norm_num [minStrong,charge,tightMoment,avgMajor,ca,cb,cc,gain,gainAvg,tilted,xp,den,
      Finset.sum_range_succ,Nat.factorial,Nat.choose]

theorem p19_interval : 0.9998646773 < p 19 ∧ p 19 < 0.9999084246 := by
  apply interval_rule 17 (z := 0.51) <;>
    norm_num [minStrong,charge,tightMoment,avgMajor,ca,cb,cc,gain,gainAvg,tilted,xp,den,
      Finset.sum_range_succ,Nat.factorial,Nat.choose]

theorem p20_interval : 0.9999290336 < p 20 ∧ p 20 < 0.9999523113 := by
  apply interval_rule 18 (z := 0.51) <;>
    norm_num [minStrong,charge,tightMoment,avgMajor,ca,cb,cc,gain,gainAvg,tilted,xp,den,
      Finset.sum_range_succ,Nat.factorial,Nat.choose]

theorem p21_interval : 0.9999627058 < p 21 ∧ p 21 < 0.9999752048 := by
  apply interval_rule 19 (z := 0.51) <;>
    norm_num [minStrong,charge,tightMoment,avgMajor,ca,cb,cc,gain,gainAvg,tilted,xp,den,
      Finset.sum_range_succ,Nat.factorial,Nat.choose]

theorem p22_interval : 0.9999803550 < p 22 ∧ p 22 < 0.9999871269 := by
  apply interval_rule 20 (z := 0.51) <;>
    norm_num [minStrong,charge,tightMoment,avgMajor,ca,cb,cc,gain,gainAvg,tilted,xp,den,
      Finset.sum_range_succ,Nat.factorial,Nat.choose]

theorem p23_interval : 0.9999896245 < p 23 ∧ p 23 < 0.9999933256 := by
  apply interval_rule 21 (z := 0.51) <;>
    norm_num [minStrong,charge,tightMoment,avgMajor,ca,cb,cc,gain,gainAvg,tilted,xp,den,
      Finset.sum_range_succ,Nat.factorial,Nat.choose]

theorem p24_interval : 0.9999945039 < p 24 ∧ p 24 < 0.9999965439 := by
  apply interval_rule 22 (z := 0.51) <;>
    norm_num [minStrong,charge,tightMoment,avgMajor,ca,cb,cc,gain,gainAvg,tilted,xp,den,
      Finset.sum_range_succ,Nat.factorial,Nat.choose]

theorem p25_interval : 0.9999970790 < p 25 ∧ p 25 < 0.9999982125 := by
  apply interval_rule 23 (z := 0.51) <;>
    norm_num [minStrong,charge,tightMoment,avgMajor,ca,cb,cc,gain,gainAvg,tilted,xp,den,
      Finset.sum_range_succ,Nat.factorial,Nat.choose]
end Ngon
