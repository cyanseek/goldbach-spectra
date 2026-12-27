# 哥德巴赫表示的特征和

[English](README.md) · [Lean 声明与公理核验](check.log) · [取样与容量](Capacity.md)

给定偶数 $N\ge4$，用有序对计数，两个相同素数只计一次。[Lean 证明](DoubledGoldbach.lean)允许在 $N$ 之后给权重留出一段平滑过渡区，仍然精确恢复表示数。

对模 $2N$ 的每个狄利克雷特征，记 $S_\chi$ 为所有满足 $2p<3N$、与 $2N$ 互素的素数上的 $w(p)\chi(p)$ 之和。权重为实数，在不超过 $N$ 的素数处等于 1。则

$$
R(N)=\mathbf 1_{\mathbb P}(N/2)+\frac{1}{\varphi(2N)}\sum_{\chi\bmod 2N}\Re\chi(N-1)\,|S_\chi|^2.
$$

奇数乘以 $N-1$ 等于在模 $2N$ 下反射到 $N-p$。正交性只留下和同余于 $N$ 的项。下一个可能的和是 $3N$，被严格支撑界排除。以 10 为例，特征和给出 3+7 和 7+3，另补 5+5。若取样范围内权重的绝对值至多为 1，复数输入在全体特征上的均方误差至多为 $1/(64N)$，则计算结果偏差至多为 $25/64$，四舍五入即可还原计数。逐个偶数证明此数为正仍是未解步骤。

[第二组证明](Capacity.lean)从任意有限集的多项式取样界推出范德蒙德乘积下界。代入哥德巴赫加数，可覆盖[平台容量题](https://www.goldbach.tech/?lang=en&lemma=L-goldbach-alpoge-research-fekete-reflected-capacity)要求的全部阶数。此推论保留[取样条件](https://www.goldbach.tech/?lang=en&lemma=L-goldbach-alpoge-research-polynomial-norming-set)。

## 复验

用 [elan](https://github.com/leanprover/elan) 安装 Lean，在仓库根目录执行

```sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true Audit.lean
```

版本由仓库固定。[核验入口](Audit.lean)逐条列出主要声明。公理报告不显示定理的显式前提，使用时请同时核对定理类型。

工作参考[李嘉旻、刘建亚的宇称投影](https://mrc.sdu.edu.cn/info/1018/2233.htm)与 [OpenAI 的新一批预印本](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/history.md)。以上有限证明只依赖 Mathlib，不需要 BSD 或 GRH。研究及实现有 AI 辅助。[Apache-2.0](LICENSE)。
