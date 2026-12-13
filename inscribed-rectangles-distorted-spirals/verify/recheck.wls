#!/usr/bin/env wolframscript
(* Independent recheck (Wolfram Language; shares no code with check.py or figs.py).
   1. Symbolic: Lemma 2.1, Lemma 2.2, the Jacobian 16 Sin[theta], equation (14).
   2. High precision: re-solve the rectangles printed by figs.py and check.py from their printed times
      with FindRoot at WorkingPrecision 40, and test them geometrically. *)

fails = 0;
report[name_, ok_] := (Print[If[TrueQ[ok], "PASS  ", "FAIL  "], name]; If[!TrueQ[ok], fails++]);

(* 1. symbolic *)
k = Tan[th/2]; a = 1/(1 + I k); b = I k/(1 + I k);
z = a y + b x; w = b y + a x;
report["Lemma 2.1: z + w = x + y",
  Simplify[z + w - x - y] === 0];
report["Lemma 2.1: z - w = Exp[-I th](y - x) for -Pi < th < Pi",
  FullSimplify[(z - w) - Exp[-I th] (y - x), -Pi < th < Pi] === 0];
report["Lemma 2.2: alternating squared radii vanish",
  Simplify[ComplexExpand[Abs[x1 + I x2]^2 - Abs[z]^2 + Abs[y1 + I y2]^2 - Abs[w]^2 /. {x -> x1 + I x2, y -> y1 + I y2}],
    Element[{x1, x2, y1, y2, th}, Reals] && -Pi < th < Pi] === 0];
report["Lemma 2.3: Jacobian determinant 16 Sin[th]",
  Simplify[Det[{{2, 0, 2}, {2 Cos[th], 2 Sin[th], 2}, {-2, 0, 2}}] - 16 Sin[th]] === 0];
sys = {{-kk (v + p u), -p}, {(v + q u)/kk, -q}};
report["Equation (14): kk Det = (p + kk^2 q) v + (1 + kk^2) p q u",
  Simplify[kk Det[sys] - ((p + kk^2 q) v + (1 + kk^2) p q u)] === 0];

(* 2. high precision rectangles *)
geom[{p1_, p2_, p3_, p4_}, theta_] := Module[{d1 = p3 - p1, d2 = p4 - p2, ang},
  ang = Abs[Arg[d1/d2]]; ang = Min[ang, Pi - ang];
  Max[Abs[Abs[d1] - Abs[d2]], Abs[(p1 + p3)/2 - (p2 + p4)/2], Abs[ang - Min[theta, Pi - theta]]]];
solveRect[curve_, theta_, t0_] := Module[{tt, A, B, kk = Tan[theta/2], sol, P, eqs},
  A = 1/(1 + I kk); B = I kk/(1 + I kk);
  P = Table[curve[tt[i]], {i, 4}];
  eqs = {P[[2]] - (A P[[3]] + B P[[1]]), P[[4]] - (B P[[3]] + A P[[1]])};
  sol = FindRoot[Flatten[{Re[#], Im[#]} & /@ eqs] == 0, Transpose[{Array[tt, 4], t0}],
    WorkingPrecision -> 40, AccuracyGoal -> 35, PrecisionGoal -> 35, MaxIterations -> 200];
  {Array[tt, 4] /. sol, P /. sol}];

v0 = 4/10;
fig1[t_] := Module[{r = (1 + t)^(-1/2), p}, p = r Exp[2 Pi I t]; p + v0 r];
{ts, pts} = solveRect[fig1, Pi/2, SetPrecision[{26.817672, 31.045199, 49.293875, 39.592937}, 40]];
report["Figure 1 square on p + v|p| distorted spiral (40 digits), times " <> ToString[N[ts, 8]],
  geom[pts, Pi/2] < 10^-30 && Max[Abs[ts - {26.817672, 31.045199, 49.293875, 39.592937}]] < 10^-5];

lin[t_] := Module[{p = t^(-1/2) Exp[2 Pi I t]}, 2 Re[p] + I Im[p]/2];
Do[
  {ts, pts} = solveRect[lin, Pi/3, SetPrecision[t0, 40]];
  report["pi/3-rectangle on diag(2,1/2) spiral near t = " <> ToString[Round[t0[[1]]]] <> " (40 digits)",
    geom[pts, Pi/3] < 10^-30 && Max[Abs[ts - t0]] < 10^-4],
  {t0, {{91.84872, 100.14613, 130.18070, 116.81536}, {319.81254, 336.18576, 390.22879, 368.77059}}}];

Print[If[fails == 0, "ALL PASS", "FAILED: " <> ToString[fails]]];
Exit[If[fails == 0, 0, 1]];
