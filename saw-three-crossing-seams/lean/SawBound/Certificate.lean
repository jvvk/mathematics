import SawBound.Positive
open Finset
open scoped ENNReal
noncomputable section
namespace SawBound
def S : ℕ := 72057594037927936
def factor : ℕ := 71010506477427281
def m : ℕ := 71707670591217509
def z : ℕ := 385991980983321
def point : ℝ := 7006564951765643774 / 2^64
def X := ENNReal.ofReal point
def unit (n : ℕ) := ENNReal.ofReal ((n : ℝ) / S)

def Blo (i : ℕ) : ℕ :=
  [0, 60894295851706364, 55233607462482738, 51660236406239831, 49135885374702863, 47234799891973185, 45744221412953734, 44543344772184385, 43557333130023919, 42736804531136972, 42047572571644758, 41465060815255040, 40971055390084639, 40551715300308159, 40196299832871776, 39896324886008636, 39644986369204345, 39436755685458761][i]?.getD 0
def Bhi (i : ℕ) : ℕ :=
  [0, 60894295851714614, 55233607462773053, 51660236407939317, 49135885379618597, 47234799902033592, 45744221429905346, 44543344797528948, 43557333165060149, 42736804577029519, 42047572629490295, 41465060886137348, 40971055475118814, 40551715400676299, 40196299949852675, 39896325021003813, 39644986523762055, 39436755861297431][i]?.getD 0
def Ilo (i : ℕ) : ℕ :=
  [0, 60894295851706364, 3773170616307170, 1794899524033938, 1069907966761110, 726057257772708, 533712235868840, 413983695923742, 333778360547497, 277100118825222, 235386341751402, 203689388850285, 178975371076401, 159293182823186, 143338028592798, 130208219386854, 119262808230461, 110034614610312][i]?.getD 0
def Ihi (i : ℕ) : ℕ :=
  [0, 60894295851714614, 3773170616611430, 1794899526242643, 1069907975234118, 726057281160773, 533712289682259, 413983807460527, 333778577930204, 277100527167384, 235387091879107, 203690748256121, 178977814298550, 159297551759128, 143345816872467, 130222076819174, 119287435643480, 110078351217758][i]?.getD 0
def startLo (i : ℕ) : ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 198231123311021, 72242220695758, 55174604610714, 46482021032303, 41020513711959, 37212061115842, 34430319659368, 32411968477303, 31089677483947, 30597275732044, 31685222318960][i]?.getD 0
def startHi (i : ℕ) : ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 198231789063189, 72242405008091, 55174726075974, 46482133665164, 41020666667158, 37212339934095, 34430908230056, 32413289531702, 31092752074400, 30604774798124, 31705534018720][i]?.getD 0
def gainLo (i : ℕ) : ℕ :=
  [0, 150321937782830, 43595967743980, 33996317124158, 29077670858974, 25962484043958, 23700239889838, 21903035923630, 20393483426185, 19088597937538, 17952246252230, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0
def gainHi (i : ℕ) : ℕ :=
  [0, 150323319341670, 43596280813021, 33996501302182, 29077792157850, 25962569538932, 23700303031256, 21903084255633, 20393521705640, 19088629849020, 17952276066878, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
theorem b_arithmetic (d : ℕ) (h : d ∈ Ico 1 18) :
    Ilo d * S + (∑ i ∈ Ico 1 d, Ihi i * Bhi (d-i)) ≤ Blo d * S ∧
    Bhi d * S ≤ Ihi d * S + ∑ i ∈ Ico 1 d, Ilo i * Blo (d-i) := by
  have ht : ∀ d ∈ Ico 1 18,
      Ilo d * S + (∑ i ∈ Ico 1 d, Ihi i * Bhi (d-i)) ≤ Blo d * S ∧
      Bhi d * S ≤ Ihi d * S + ∑ i ∈ Ico 1 d, Ilo i * Blo (d-i) := by decide
  exact ht d h

theorem score_arithmetic :
    (∑ i ∈ Ico 1 18, Ilo i) + (∑ i ∈ Ico 7 18, startLo i) = m := by decide
theorem gain_arithmetic : (∑ i ∈ Ico 1 11, gainLo i) = z := by decide
theorem cert_totals :
    (∑ i ∈ Ico 1 18, Ilo i) = 71097093583068290 ∧
    (∑ i ∈ Ico 1 18, Ihi i) = 71097193339949737 ∧
    (∑ i ∈ Ico 1 18, Ihi i) + (∑ i ∈ Ico 7 18, startHi i) = 71707804659016410 ∧
    (∀ i ∈ Ico 1 11, gainLo i ≤ gainHi i) ∧
    S = 2^56 ∧ m*S+factor*z = 5194491702933266273845222494811625 ∧
    S^2 = 5192296858534827628530496329220096 ∧
    m*S+factor*z-S^2 = 2194844398438645314726165591529 ∧
    100000*2^64-263278*7006564951765643774 = 68828 := by decide

theorem running7 :
    (∑ i ∈ Ico 1 18, Ilo i) + (∑ i ∈ Ico 7 8, startLo i) = 71295324706379311 ∧
    (∑ i ∈ Ico 1 18, Ihi i) + (∑ i ∈ Ico 7 8, startHi i) = 71295425129012926 ∧
    startLo 7 ≤ startHi 7 := by decide
theorem running8 :
    (∑ i ∈ Ico 1 18, Ilo i) + (∑ i ∈ Ico 7 9, startLo i) = 71367566927075069 ∧
    (∑ i ∈ Ico 1 18, Ihi i) + (∑ i ∈ Ico 7 9, startHi i) = 71367667534021017 ∧
    startLo 8 ≤ startHi 8 := by decide
theorem running9 :
    (∑ i ∈ Ico 1 18, Ilo i) + (∑ i ∈ Ico 7 10, startLo i) = 71422741531685783 ∧
    (∑ i ∈ Ico 1 18, Ihi i) + (∑ i ∈ Ico 7 10, startHi i) = 71422842260096991 ∧
    startLo 9 ≤ startHi 9 := by decide
theorem running10 :
    (∑ i ∈ Ico 1 18, Ilo i) + (∑ i ∈ Ico 7 11, startLo i) = 71469223552718086 ∧
    (∑ i ∈ Ico 1 18, Ihi i) + (∑ i ∈ Ico 7 11, startHi i) = 71469324393762155 ∧
    startLo 10 ≤ startHi 10 := by decide
theorem running11 :
    (∑ i ∈ Ico 1 18, Ilo i) + (∑ i ∈ Ico 7 12, startLo i) = 71510244066430045 ∧
    (∑ i ∈ Ico 1 18, Ihi i) + (∑ i ∈ Ico 7 12, startHi i) = 71510345060429313 ∧
    startLo 11 ≤ startHi 11 := by decide
theorem running12 :
    (∑ i ∈ Ico 1 18, Ilo i) + (∑ i ∈ Ico 7 13, startLo i) = 71547456127545887 ∧
    (∑ i ∈ Ico 1 18, Ihi i) + (∑ i ∈ Ico 7 13, startHi i) = 71547557400363408 ∧
    startLo 12 ≤ startHi 12 := by decide
theorem running13 :
    (∑ i ∈ Ico 1 18, Ilo i) + (∑ i ∈ Ico 7 14, startLo i) = 71581886447205255 ∧
    (∑ i ∈ Ico 1 18, Ihi i) + (∑ i ∈ Ico 7 14, startHi i) = 71581988308593464 ∧
    startLo 13 ≤ startHi 13 := by decide
theorem running14 :
    (∑ i ∈ Ico 1 18, Ilo i) + (∑ i ∈ Ico 7 15, startLo i) = 71614298415682558 ∧
    (∑ i ∈ Ico 1 18, Ihi i) + (∑ i ∈ Ico 7 15, startHi i) = 71614401598125166 ∧
    startLo 14 ≤ startHi 14 := by decide
theorem running15 :
    (∑ i ∈ Ico 1 18, Ilo i) + (∑ i ∈ Ico 7 16, startLo i) = 71645388093166505 ∧
    (∑ i ∈ Ico 1 18, Ihi i) + (∑ i ∈ Ico 7 16, startHi i) = 71645494350199566 ∧
    startLo 15 ≤ startHi 15 := by decide
theorem running16 :
    (∑ i ∈ Ico 1 18, Ilo i) + (∑ i ∈ Ico 7 17, startLo i) = 71675985368898549 ∧
    (∑ i ∈ Ico 1 18, Ihi i) + (∑ i ∈ Ico 7 17, startHi i) = 71676099124997690 ∧
    startLo 16 ≤ startHi 16 := by decide
theorem running17 :
    (∑ i ∈ Ico 1 18, Ilo i) + (∑ i ∈ Ico 7 18, startLo i) = 71707670591217509 ∧
    (∑ i ∈ Ico 1 18, Ihi i) + (∑ i ∈ Ico 7 18, startHi i) = 71707804659016410 ∧
    startLo 17 ≤ startHi 17 := by decide

theorem S_pos : (0 : ℝ) < S := by norm_num [S]
theorem unit_sum {α : Type} (s : Finset α) (f : α → ℕ) :
    unit (∑ i ∈ s, f i) = ∑ i ∈ s, unit (f i) := by
  simp only [unit, Nat.cast_sum, Finset.sum_div]
  exact ENNReal.ofReal_sum_of_nonneg (by intros; positivity)

theorem unit_pos {n : ℕ} (h : 0 < n) : 0 < unit n :=
  ENNReal.ofReal_pos.mpr (div_pos (by exact_mod_cast h) S_pos)

theorem unit_add (a b : ℕ) : unit (a+b) = unit a + unit b := by
  simp only [unit,Nat.cast_add,add_div]
  exact ENNReal.ofReal_add (by positivity) (by positivity)

theorem component {u v y : ℕ} (h : factor*u < S*v + factor*y) :
    unit factor * unit u < unit v + unit factor * unit y := by
  have hr : (factor : ℝ)*u < (S : ℝ)*v + (factor : ℝ)*y := by exact_mod_cast h
  unfold unit
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr
  have hp := S_pos
  field_simp
  linarith

theorem surplus : 1 < unit m + unit factor * unit z := by
  unfold unit
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_one]
  apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr
  norm_num [S,m,factor,z]

theorem target : 1 / point = (9223372036854775808 / 3503282475882821887 : ℝ) ∧
    (2.63278 : ℝ) < 1 / point := by norm_num [point]
end SawBound
