# 哥德巴赫表示的特征和

[English](README.md) · [Lean 声明与公理核验](check.log) · [取样与容量](Capacity.md)

## 从算术上同调到有限高度零点公式

[两种构造与证明](Seams.md)给出用 OpenAI 新框架的不相交取值窗口计算有序素数对个数的方法。另有一条独立的经典解析证明。对 $q=2^s\ge64$，只用 $q/8$ 个奇本原特征、高度不超过 $4s+44$ 的非平凡零点，可同时恢复所有和不超过 $q/12$ 的**每一对素数**。各特征共有的加法项经投影抵消。[两份](SeamCount.lean) [Lean 证明](QuarterZeros.lean)覆盖有限转换，解析估计和上同调输入另列。[区间核验数据](sector-results.json) · [复现脚本](certify_sector.py)

## 多少个傅里叶功率能确定表示数

在 $N=2^a\ge8$ 以下的奇数位置，若已知入选位置个数，一个[精确分圆代数值](DyadicCounts.md)就能读出有序表示数。未知时两个足够，且对 $N\ge32$，即使只问有无表示也需要两个。若预选各行的系数模不超过 1，归一化误差为 $2^{-d_i}$，已知 $2\le M\le N/4$ 个位置入选，则判定也需要 $\log_2\binom{N/4}{\lfloor M/2\rfloor}\le2\sum_i(d_i+2)$。精确公式适用于素数，必要性结论针对所有这类二值输入。

[自由实权和复权](FreeGuard.md)另有精确门槛。以 $N=64$ 为例，实权最少需要 16 个功率值，加入完整的半段缓冲区后增至 34 个。允许逐次根据结果选取特征且权重严格为正时也成立。文中说明了这一障碍与正插值的关系。

[可恢复性判据](Recoverability.lean) · [必要性构造](PowerWitness.lean) · [二次幂目标](DyadicPower.lean) · [位数下界](PairPacking.lean) · [整数核验](verify_powers.py)

## 同一导子，零点高度降至八分之七

对充分大的 $q=2^s$ 和 $1\le K\le10^{-14}\log q$，仅用导子为 $q$ 的本原特征、[高度不超过 $7/8$ 的零点](HeightSevenEighths.md)，可以恢复 $X=Kq$ 以内的全部素数以及和不超过 $X$ 的全部有序素数对。这个结论不要求 GRH。[逐次舍入算法](LogPeriod.md)先试除到 $(2X)^{1/8}$，需要 $O(X/\log X)$ 个加权和、总共 $O(X)$ 个聚合数据位，重复使用也计入 $O(X)$ 次零点评值。省去预筛的方案所需数据更多。这是渐近结论，区间证书验证常数，小规模矩检验使用合成误差。

[Lean 局部取值和舍入](DyadicKernel.lean) · [高度证书](verify_seven_eighths.log) · [检查程序](verify_log_period.py) · [哪一类论证在对数阶遇到限制](GapBoundary.md) · [正平移的高度下界](TranslationLimit.md) · [误差分位数](FourierQuantiles.md) · [预筛后的误差](SievedGains.md)

## 高度小于 1，恢复范围跨越多个周期

对充分大的 $q=2^s$，取 $X=Kq$，其中 $1\le K\le 10^{-12}\sqrt{\log q}$。[跨周期恢复](BeyondPeriod.md)只用**同一导子下高度不超过 $19/20$ 的零点**。奇、偶两类本原特征分开正负号，多个矩分开同一剩余类中的整数。预先试除到 $(2X)^{1/8}$ 时，合计只需 $O(X/\log X)$ 个加权和，聚合数据总量为 $O(X)$ 位。另一个版本不需要试除，适用范围较短，位数要求较高。这些是渐近结论。

[矩和总量的 Lean 证明](AliasMoments.lean) · [合成扰动的有限检查](verify_beyond.py) · [稀疏傅里叶取样](SparseFourier.md) · [一般已知支撑的下界](SparseObstruction.md) · [高度 8 的单一测试](SparseGaussian.md)

## 零点高度和特征数量

* **高度 3，无需 GRH。** 对 $q=2^s\ge64$，从 $q/8$ 个奇本原特征恢复到 $q/8$ 的所有有序素数对。[证明](HeightThree.md)把两列剩余类的正负误差分别估计，允许额外平均误差 $B/128$。[Lean 判定](HeightThree.lean) · [247 个零点定位区间](height-three.json) · [独立复核](height_three.py)

* **高度 8，无需 GRH。** 对每个 $q=2^s\ge64$，同一组 $q/8$ 个特征可恢复到 $q/8$ 的全部素数和有序素数对。[高斯测试](Gaussian.md)引入逆剩余类，[二元联立的 Lean 证明](Reflected.lean)将它消去。对模数 64、128、256、512 的[区间核验](verify_gaussian.py)直接包围 [775 个零点](gaussian-results.json)。
* **高度低于 1。** 当 $s\ge6000$ 时，[正平移](GaussianBarrier.md)把恢复到 $q/2^{20}$ 所需的高度降到 $19/20$。若增长指数和整条临界带上的绝对尾界满足文中条件，调和测度给出高度必须大于 $0.64$ 的限制。[常数复核](verify_band.py)
* **减少特征数。** [单一实测试](Aliasing.md)以 $O(q/\log q)$ 个特征、$O(\log q)$ 高度和每包 $O(\log q)$ 位精度恢复到 $q$。匹配的下界适用于独立二值标签模型。[有限解码检验](verify_alias.py)

## 移动区间和局部限制

[两份平移频谱的乘积](ShiftedGoldbach.md)允许每个偶数单独选择计数区间。采用 [OpenAI 定理 1.1](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Artin-holomorphy-and-positive-interpolation-December-25-2026/paper.pdf)的狄利克雷情形，13 个公开问题的相应结论在共同的 $O(\sqrt X\log^C X)$ 例外集外成立。同一对素数的四个邻数可筛到 $N$ 的固定正次幂，例外为 $O_\epsilon(X^{1/2+\epsilon})$。文中另给例外集较大的第二条路线。[圆周估计 Lean](Shifted.lean) · [局部恒等式](Matched.lean) · [算术核验](verify_shifted.py)

[分母的精确门槛](Resonance.md)给出每个固定实频率的公式，主项采用邻近的低分母有理数。在同一假设下，直接采用原有理主项可以统一处理 $X^{3/4-\epsilon}$ 以内的分母。对任何固定的 $B$，扩大到 $X^{3/4}/(\log X)^B$ 便有**无条件反例**。奇素数连乘积决定过渡位置及临界点。[局部均方与邻近分数的 Lean 证明](Resonance.lean) · [精确检查](verify_resonance.py)

## 从真实素数对生成的整数

令 $A=\{p-1:p,\ N-p\ \text{都是素数}\}$。任取固定 $B>0$，在 $[X,2X]$ 中除去 $O_B(X/\log^B X)$ 个例外偶数后，[所有 $ab+c$ 的集合](PredecessorExpansion.md)和 $N^2$ 以内的许可整数只相差 $o(N^2)$ 项。若 $3\mid N$，许可整数是所有偶数。若 $N$ 除以 3 余 1 或 2，许可整数分别是模 6 余 2 或 0 的数。覆盖比例分别趋向 **1/2 和 1/6**。关键是允许随目标选取对数相位的频率，把素数分布的 $N$ 尺度接到乘积的 $N^2$ 尺度。

同一例外上界下，还有[小比值和乘法碰撞](Predecessor.md)、[两端平移后的联合 Erdős–Kac 定律](Kac.md)、[中心等比数列和粗数补项](PacketModel.md)及[所有互素拆分的三项根基界](Radicals.md)。加上[已有的七项测试](Contact.md)，共在**密度为一的目标集**上达到 19 个关联题面的数值门槛。以上均不依赖 GRH，尚有例外偶数。[和积与矩的有限恒等式](PrimeExpansion.lean) · [比值化简](Predecessor.lean) · [等比数列验证](verify_packets.py) · [反演验证](verify_sumproduct.py)

## 加数的二次剩余

[精确秩判据](ResidueWindow.md)处理了素数幂提升和素数恰等于模数的情形。对几乎所有偶数 $N$，在 $[N^{1/4},\sqrt N]$ 内每个 $[Q,2Q)$ 区间中，除至多 $O_\epsilon(\sqrt Q)$ 个素模数外，$p(N-p)\bmod q$ 的平方根长度窗口对所有平移都达到任意给定的相对精度。[筛法证明](WindowSieve.md)还给出对称大子集内的匹配例子，完整样本能否消除例外仍待证。[秩和提升的 Lean 证明](ResidueWindow.lean) · [有限筛估计](ResidueBudget.lean) · [秩复核](verify_residue.py) · [矩复核](verify_budget.py)

## 在同一对素数上同时筛选

对几乎所有偶数，同一批中段素数对可以同时满足两个前驱数的奇平方因子限制、四个邻数的筛选，以及两素数乘积减一的平方因子限制。[联合估计](Contact.md)与[三种能量展开式](PairEnergy.md)允许共同的例外集，在 $[X,2X]$ 内至多 $O_A(X/\log^A X)$，其中 $A$ 是任意固定正数。满足文中整除条件时，模 2、3、4 的精确计数律及[抛物线恒等式](PairEnergy.lean)在例外集内也成立。[算术证明](Contact.lean) · [有限筛](ContactSieve.lean) · [重跑检查](verify_contact.py)

## Schemmel 函数的素数平方问题

**对任意正整数 $r$ 和素数 $p$，$p^2$ 都不是第 $r$ 阶稀疏 Schemmel 纪录。** 这证明了 [Defant 2015 年的猜想 1](https://math.colgate.edu/~integers/p18/p18.pdf#page=8)。[证明](DefantSquare.md)构造一个更大的半素数，其函数值不升。[素数区间引理](DefantPrime.lean)和[全称命题](DefantSquare.lean)均在 Lean 内完成。原文已排除三次及以上幂。[有限独立检查](verify_defant.py)

## 稀疏欧拉函数纪录的最大素因子

[证明与推广](PrimeCap.md) · [确定性构造](CubeSwitch.md) · [等和交换](Switches.md) · [傅里叶论证](RecordCount.md) · [有理数检查](verify_cap.py)

最大素因子除以 $\log n$ 的聚点恰为 $[1,2]$。固定 $R=n/\operatorname{rad}(n)$ 时，区间为 $[1,1+1/R]$。第二大素因子、最小缺失素数除以 $\log n$ 都趋于 1。由此在没有平衡半素数附加假设的情形下得到 [Masser 与 Shiu 1986 年附录](https://msp.org/pjm/1986/121-2/pjm-v121-n2-p11-s.pdf#page=19)的 (A.2) 与 (A.3)。这里给出纸面证明，并用 [Lean 验证有限步骤](PrimeCap.lean)，包括从两次比较推出所有素因子的上界。

把 $R$ 的素因子按重数降序排列，取对数并除以 $\log\log n$。[全部逐坐标极限](RepeatSpectrum.md)组成一个无限维单纯形。即便 $R\sim\log n$，每一个固定坐标也可以都趋于零。文中还给出按精确重数分类的联合极限。[Lean 中的有限不等式、极限与 $\ell^1$ 距离](RepeatBudget.lean)

## 素数连乘积附近有多少真纪录

[下界证明](RecordLowerPairs.md)给出 $\log F(x)\gg(\log\log x/\log\log\log x)^2$，从而真纪录的个数最终超过 $\log x$ 的任意固定次幂。[有限 Gram 矩阵判据](RecordGram.lean)及从近邻乘积到真纪录的步骤已在 Lean 中证明。筛法和渐近估计保留纸面论证。[403 个候选支撑的精确算例](verify_gram.py)

[利用乘积次序反转的上界](VCBounds.md)给出 $\log F(x)\ll(\log x)^{0.246}$，采用 Baker、Harman 和 Pintz 的短区间结果。换用 Li 的下界得到 $0.244$，采用经典黎曼假设得到 $0.237$。[交换和有限支撑计数](VCExchange.lean)与[分母比较](Harmonic.lean)有 Lean 核验，傅里叶分析为纸面证明。

## 最大素因子的立方

**在任何正整数阶下，最大素因子的立方都不整除纪录数。** [Defant 猜想 2](https://math.colgate.edu/~integers/p18/p18.pdf#page=12) 的[无条件证明](DEFANT-CUBE-UNCONDITIONAL.md)还给出更强的结论。当 $p\ge3\cdot10^9$ 时，全部重复因子的乘积 $n/\operatorname{rad}(n)<p^2$。关键是找到一个短区间，其中既有整除纪录数的素数，也有不整除它的素数。[Lean 证明](DefantWindow.lean)明确保留了两项外部输入，即[解析构造](DEFANT-CUBE.md)和新窗口论证，以及[有限整数核验](check_defant_cube.cpp)。[数值余量](verify_defant_window.py) · [用 RH 的独立证明](DEFANT-CUBE-RH.md) · [三素数积的更短区间](PRIME-PRODUCT-WINDOWS.md)

## 哪些乘积一定是纪录

对任意素数 $5\le p<v$，若 $(v-p)^2<2(p-1)$，从截至 $v$ 的素数连乘积删去 $p$ 后仍是纪录。[平方判据](Holes.md) · [Lean](SquareWindow.lean) · [5,459,732 组证书计数](verify_square.py)

[分离多项式](Holes.md)给出从素数连乘积删去若干指定素数后仍为纪录的条件。[另一个完整判据](EqualCountRecord.lean)覆盖同一素因子数的一整段整数，并有[局部计数的匹配上下界](RecordLocalScale.md)。对 Schemmel 纪录，给定 $p>r$，最大素因子为 $p$ 且其指数恰好为二的纪录存在，当且仅当下一素数大于 $p+r$。[证明](DEFANT-SHARP.md) · [完整 Lean](DefantSharp.lean)

## 单缺口的等号判据和三缺口反例

令 $l$ 为素数 $v$ 的前一个素数，从截至 $v$ 的素数连乘积删去素数 $5\le p\le l$，并假设 $v-p<p-1$。若 $(v-p)(l-p)<2(p-1)$，所得整数是欧拉函数纪录。若取等，**恰在 $l+(v-p)+2$ 是素数时失败**。[严格判据与分类](FixedPrimeWindows.md) · [完整 Lean 证明](PrimeBoundary.lean) · [3,113,843 个起点的核验](verify_gap_endpoints.py)

[一或两个缺口的平方判据](GapRigidity.md)在三个缺口时有[完整 Lean 反例](ThreeGaps.lean)，顶点是 $826957$。另用已发表的素数区间估计和其中的计算，将两个连续素数问题的例外数估至 $O_\epsilon(X^{0.07+\epsilon})$。逐点极限和所有起点的断言仍未解决。

## 稀疏欧拉函数纪录的和积问题

$x+y$ 和 $xy$ 能同时都是稀疏欧拉函数纪录吗？**不能。** 这回答了 [Das、Eyyunni 和 Patil 的第 8 问](https://arxiv.org/pdf/1907.09923#page=20)，适用于原题的整个集合 $N_1$。设 $z=xy$，将它的每个不同素因子各去掉一次。剩下的数必须既小于 2310 又至少是 2310，矛盾。[完整 Lean 证明](SumProduct.lean)还得到更一般的两个纪录间的限制。[推导全文](SumProduct.md) · [有限整数交叉检查](verify_sum_product.py)

## 第三个连续素数窗口

同一篇论文的[第 7 问后半](https://arxiv.org/pdf/1907.09923#page=20)得到肯定答案。集合 $Y_3$ 无限。[原证明](ThirdWindow.md)给出 $X$ 以内至多 $O(X^{2/3})$ 个例外起点，[平方窗口](Holes.md#a-square-window-for-one-omission)进一步收紧到 $O(\sqrt X)$。[Lean](ThirdWindow.lean)覆盖无限性和分段求和前的有限估计。前半问要求 $Y_2$ 对每个起点都成立，仍未解决。

## 从选模数得到的计数结果

每个模数需要的全体特征数等于欧拉函数值。考察所有比后面任何整数的欧拉函数值都小的纪录点，[计数稿](SparseTotient.md)证明只做一次必要比较，$x$ 以内留下的候选就至多有 $\exp(O(\sqrt{\log x/\log\log x}))$ 个。这个上界收紧了 Masser 与 Shiu 1986 年定理 4 的估计，还可限制可容许元组极值密度的不同取值个数。[总上界已完整通过 Lean](SparseCount.lean)。另有[匹配下界的纸面证明](SharpComparison.md)，仅适用于一次比较所得的较大候选集。[独立程序](verify_sparse.py)在一百万以内找到 278 个候选，其中 150 个是纪录点。

## 主要结果和证明范围

| 问题 | 结果 | 可核验证据 |
| --- | --- | --- |
| 一组数据能否反复使用 | 取二次幂模数 $q$，每个特征只用一个 $\log L(2,\chi)$ 主值。平均绝对误差至多 $1/(4q^2)$ 时，同时恢复 $N\le q/2$ 的全部有序素数对。 | [完整 Lean 证明与区间复验](ONE-SAMPLE.md) |
| 能否用完整周期 | 任取 $q>X$，配合模数的素因子表与完全平方检查，可恢复所有 $N\le X$ 的表示。显式选择使样本数为 $o(X)$，与这类模数所需最少样本数之比趋于 1。 | [全区间与反例](FULL-RESIDUES.md) · [选模数的 Lean 证明](SmoothModulus.md) |
| 增大取样点能否减少特征数 | 任意模数可用。取模 1 时，单个 $\log\zeta(2X+1)$ 即可恢复全部表示，所需精度为 $X\log X$ 量级的比特数。 | [Lean 与区间复验](HIGH-SAMPLES.md) |
| 李刘原窗口能否保留 | 两组奇特征可消去共同对角项。固定平滑窗下，给定低处矩缺口，可用 $O((\log\log N)^2)$ 高度推出所需的临界线非中心矩缺口。 | [双奇矩](Energy.md) · [截断条件及形式化边界](FixedWindow.md) |
| 删行如何影响 Gram 行列式 | 对可逆混合的范德蒙德分块，精确分离重复节点与观测行不足造成的零点阶数。 | [矩阵证明与稳定性](LocalRank.md) |
| 能否只用奇本原特征 | 模 $4m$ 的四分之一特征可恢复首四分之一周期上紧支撑的冯·芒戈尔特加权信号。模数为二次幂时，恰好取全部奇本原特征。 | [有限部分 Lean 证明](Quarter.md) |
| 零点需要多高 | 对给定偶数 $N$，用高度不超过 $24(\lceil\log_2(2N)\rceil+6)$ 的零点、局部修正及中点素性一位信息，在线性消去高次素数幂后恢复计数。 | [解析证明及区间证书](FiniteHeight.md) · [从误差界起的 Lean 证明](PowerFilter.lean) |
| 正插值能给出符号吗 | 对一般带标签测试函数，即便固定单侧质量和零点能量，满足共轭对称的相干和仍可任意指定。 | [依赖新预印本的推导](PositiveBoundary.md) |
| 加数分布有多均匀 | 对几乎所有偶数，给出相对 Gram 行列式的一阶修正，维数可取对数的任意固定次幂。对数势在三个位置的控制还可推出两项统计界。 | [保留例外集的解析证明](Comparison.md) · [带前提的 Lean 推论](Profiles.md) |

几种恢复方法的输入不同。尚未证明对所有偶数都有表示，也未证明比筛法更快。

## 留出平滑区间的精确计数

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
