from pathlib import Path
rows=[line.split() for line in Path('given/certificate48.txt').read_text().splitlines()]
p=Path('SawBound/Certificate.lean')
with p.open("w") as file:
 def emit(s):print(s,file=file)
 emit('''import SawBound.Positive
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
''')
 for typ,col,name in [('width',3,'Blo'),('width',4,'Bhi'),('width',6,'Ilo'),('width',7,'Ihi'),('start',3,'startLo'),('start',4,'startHi'),('distance',3,'gainLo'),('distance',4,'gainHi')]:
  vals=[0]*18
  for row in rows:
   if row[0]==typ: vals[int(row[1])]=int(row[col])
  emit(f'def {name} (i : ℕ) : ℕ :=\n  {vals}[i]?.getD 0')
 emit('''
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
''')
 for row in rows:
  if row[0]=='start':
   k=int(row[1])
   emit(f'''theorem running{k} :
    (∑ i ∈ Ico 1 18, Ilo i) + (∑ i ∈ Ico 7 {k+1}, startLo i) = {row[6]} ∧
    (∑ i ∈ Ico 1 18, Ihi i) + (∑ i ∈ Ico 7 {k+1}, startHi i) = {row[7]} ∧
    startLo {k} ≤ startHi {k} := by decide''')
 emit('''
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
end SawBound''')
