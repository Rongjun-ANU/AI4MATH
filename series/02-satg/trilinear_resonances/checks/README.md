# Finite checks · 有限计算

KIMI K3.1 Pro, GEMINI 4 Neon, GPT Astra 6.3 and Igniz

Proof completed 23 December 2026.

Run the commands from the extracted `trilinear_resonances` directory. The Python programs use the standard library. Use Python 3.10 or newer with assertions enabled. For the C++ program use a C++17 compiler.

```sh
python3 -B checks/exact_check.py
python3 -B checks/rerun.py
python3 -B checks/test_sensitivity.py
c++ -std=c++17 -O2 -Wall -Wextra -pedantic trilinear_resonances.cpp -o trilinear_resonances
./trilinear_resonances
./trilinear_resonances --table
```

## What each program checks

| Program | Inputs and method | Expected result |
|---|---|---|
| [exact_check.py](exact_check.py) | For $L=5$, $p=11$, enumerate four integer weight rows independently on all three legs and use the ten nonzero frequencies. Represent the eleventh roots of unity by integer coefficients modulo their cyclotomic relation. | 640 cases, including 28 triples with zero full energy. Full Parseval, both principal contributions, the fixed-pair mean, the Cauchy decomposition and the counting inequality pass. |
| [rerun.py](rerun.py) | Direct complex sums and exact rational exponent arithmetic. The default absolute tolerance for floating comparisons is $2\times10^{-8}$. | Includes 468 local energy cases, 8,448 dual evaluations on the interval and 14,664 elsewhere, all at nonzero arguments. The extra subgroup and quadruple checks are independent diagnostics outside the argument. |
| [test_sensitivity.py](test_sensitivity.py) | Make ten faulty versions of the previous program in memory, including a missing principal copy and a conjugated twist. Each must fail at its intended assertion. | All ten faults detected. No file is edited. |
| [trilinear_resonances.cpp](../trilinear_resonances.cpp) | Independent C++17 implementation for the guides. Direct character sums at $L=5$, $p=11$ with ten frequencies, including two complex patterns, constants, a zero row and a mixed pair. | Ten checks of the lower bound using character witnesses and 50 checks of the finite formulas. Absolute equality tolerance $10^{-9}$. |

The C++ program was added for this edition. The programs verify selected finite computations. The [Lean proof map](../lean/README.md) identifies the results valid for arbitrary data and the external analytic input to the asymptotic argument.

## Worked values

In `--table` mode, $j=0$ uses constant weights and $j=1$ uses the conjugate of the character with $\chi_1(2)=e^{2\pi i/10}$ on all three legs. Both interactive guides compute each physical sum directly. Entries printed very close to zero can reflect floating-point rounding.

| $j$ | $h$ | $E_h$ | $E_{\mathrm{full}}$ | $D_{ab}(h)$ |
|---|---|---|---|---|
| 0 | 1 through 10 | 111 | 222 | 0 |
| 1 | 1 | 217.992740 | 831 | −0.632023 |
| 1 | 2 | 492.820663 | 831 | 0.247426 |

In the constant case $A_0=25$. Each of the two positive square contributions in (4.3) is $25^2/(10\cdot5^4)=1/10$. The exact Python program checks their coefficients without floating-point arithmetic.

## Recreate the illustration

The guides work directly from the included files. To regenerate the [animation](../assets/windows.gif) and [first frame](../assets/windows.png) in a separate directory, use the [generator](../assets/make_animation.py) with Python and Pillow 13.0.0. It computes the ten energies from scratch. The animation shows one window every 1.2 seconds.

```sh
mkdir -p rendered
python3 assets/make_animation.py rendered
```

## 中文说明

在解压后的项目根目录中运行上面的命令。第一个 Python 程序用整数系数和分圆多项式关系核对 640 个有限算例。第二个程序直接计算复指数和，并用有理数核对指数运算。第三个程序在内存中逐一引入十处错误，要求每处错误都触发相应的断言。C++17 程序独立计算导读中的例子，使用 `--table` 可查看两组权对应的全部二十行数值。动画使用第二组权。以上有限计算均不承担渐近结论的证明。
