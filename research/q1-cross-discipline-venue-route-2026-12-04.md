# Q1-маршруты для междисциплинарной модели убеждений

**Проверено:** 4 декабря 2026 года. Это дополнение к [рабочей рекомендации маршрута](journal-route-q1-recommendation-2026-12-04.md) и [аудиту квартилей по базам](journal-quartile-bases-audit.md), а не выбор журнала от имени автора.

## Основание сравнения

Для сопоставимой таблицы ниже использован один индекс: **SCImago Journal Rank (SJR), 2025**, с указанием конкретной категории и квартиля. Квартиль по SJR нельзя переносить на Scopus CiteScore или Journal Citation Reports (JCR). SJR 2025 не подтверждает соответствие правилу вуза или фонда. По имеющемуся аудиту CiteScore 2025 у *Journal of Mathematical Psychology* и *Computational Brain & Behavior* равен Q2 в проверенных близких категориях; публичный JCR-квартиль этим аудитом не установлен. Для остальных кандидатов CiteScore/JCR здесь не верифицировался.

Содержательная оценка относится к текущей версии: математическая и Lean-спецификация есть, но психологическая валидизация модели отсутствует; H2b не готова к подтверждающему сбору, а H5 пока не прошла проверку на файлах панели. Это согласуется с [текущей рукописью](../manuscript/dynamic-belief-graph-ru.md), [Wayfinder issue #10](https://github.com/guility/human-beliefs-systems/issues/10) и [Wayfinder issue #11](https://github.com/guility/human-beliefs-systems/issues/11).

## Сравнение кандидатов

| Журнал | SJR 2025: категория и квартиль | Официальный редакционный fit | Ограничение для текущей рукописи |
|---|---|---|---|
| **Journal of Mathematical Psychology (JMP)** | Mathematics → Applied Mathematics — **Q1**; Psychology (miscellaneous) — **Q1**. | Elsevier описывает журнал как площадку для строгих количественных подходов, включая математическое, вычислительное и симуляционное моделирование; теоретические статьи допустимы при ясном существенном вкладе. Это наиболее прямой fit для узкого формального вклада с количественным следствием. | Главный рабочий маршрут, если организация принимает SJR 2025 и Applied Mathematics. Нужны сужение H1–H5 до конкретного вклада, сравнение с родственными моделями и отличимое количественное предсказание. Публичный предел длины в просмотренной официальной карточке не найден; Guide for Authors нужно сверить перед подачей. |
| **Cognitive Science** | Computer Science → Artificial Intelligence — **Q1**; Experimental and Cognitive Psychology — **Q2**; Cognitive Neuroscience — **Q2**. | Wiley прямо принимает теоретические анализы когнитивных процессов и математические/вычислительные модели. При этом статьи, сочтённые чрезмерно общими или спекулятивными, имеют низкий приоритет; модели лучше соответствуют журналу, когда реализованы, проверены и соотнесены с наблюдаемым поведением. | Сильная междисциплинарная альтернатива только если Q1 по AI удовлетворяет формальному требованию и статья станет понятной аудитории когнитивистики. Текущая непроверенная модель несёт явный риск редакционного возврата. Wiley указывает приблизительные верхние границы: Regular Article — 12 000 слов, Extended Article — 18 000 слов без references; для Extended нужно обосновать длину и значимость. |
| **Cognition** | Experimental and Cognitive Psychology — **Q1**; Cognitive Neuroscience — **Q1**; Linguistics and Language — **Q1**. | Elsevier допускает теоретические и экспериментальные работы, включая формальный анализ. Критерии включают ясный теоретический вклад и эмпирическую мотивацию, в особенности сходящиеся источники; авторы должны объяснить значение результата за пределами узкой темы. | Хорошая альтернатива по когнитивной психологии и нейронаукам, если гипотезу сузить и усилить человеческими данными или строгим, конкретным предсказанием. Косвенных ссылок плюс Lean-проверки недостаточно, чтобы называть модель валидированной. Предел слов в проверенной официальной карточке не обнаружен; его нужно проверить в актуальном Guide for Authors. |
| **Cognitive Computation** | Computer Science → Computer Science Applications — **Q1**; Cognitive Neuroscience — **Q2**; Computer Vision and Pattern Recognition — Q1, но эта категория не подходит как обоснование тематического Q1-маршрута для статьи. | Springer ориентирует журнал на оригинальные вычислительные описания естественных и искусственных когнитивных систем, в частности биологически мотивированные модели; допускаются теоретические, вычислительные, экспериментальные и интегративные работы. | Возможная цель по CS при наличии самостоятельного вычислительного результата и реализации когнитивной модели. Одна формальная спецификация на Lean без поведения/экспериментальной калибровки слабо демонстрирует такой вклад. Regular paper — до 10 000 слов, поэтому сначала нужен точный английский word count и, вероятно, существенное сокращение. |
| **Computational Brain & Behavior** | Psychology → Neuropsychology and Physiological Psychology — **Q1**; Developmental and Educational Psychology — **Q2**. | Springer указывает вычислительную основу психики, математическое моделирование, компьютерную симуляцию и эмпирические работы; журнал подчёркивает научную строгость и объяснительную ценность количественных моделей. | Уместен после человеческой поведенческой проверки; связь с neural/physiological category сейчас была бы косвенной, так как статья не предлагает нейрофизиологический механизм и не валидирована на людях. В просмотренных официальных рекомендациях отдельный лимит слов не найден; это не означает, что лимита нет. |

*Cognitive Systems Research* — содержательно близкий systems-oriented журнал, принимающий теоретические и эмпирически мотивированные статьи по когнитивным системам, AI/CS и нейронаукам, но его SJR 2025 равен **Q2**; при жёстком требовании SJR Q1 он не подходит.

## Практический вывод

1. Если допускается **SJR 2025, Mathematics → Applied Mathematics**, JMP остаётся наиболее прямым первым маршрутом для теоретической версии без новых человеческих данных. Это цель для доработки, не рекомендация немедленно отправлять текущий черновик.
2. Для Q1 в категории **Computer Science / AI** есть SJR-варианты *Cognitive Science* и *Cognitive Computation*, но их официальные требования усиливают необходимость реализованной модели, связи с поведением и ясно обозначенного вычислительного вклада. У *Cognitive Science* при этом Q2 в двух более прямых психологических/нейрокогнитивных категориях; у *Cognitive Computation* Cognitive Neuroscience также Q2.
3. Для Q1 в **когнитивной психологии/нейронауках** *Cognition* имеет более точное категориальное соответствие по SJR, но требует убедительного теоретического продвижения и эмпирической мотивации; *Computational Brain & Behavior* релевантен вычислительным моделям, однако соответствующая Q1-категория — Neuropsychology and Physiological Psychology, а не общее Neuroscience.
4. Пока организация не укажет принимаемую базу, год и категорию, ни один маршрут не закрывает формальное Q1-требование. Если обязателен Scopus CiteScore, текущие подтверждённые для JMP и CB&B значения Q2 меняют shortlist; если JCR — квартиль каждого кандидата остаётся непроверенным в этом аудите.
5. До выбора журнала текущая статья должна сохранить статус проверяемой гипотезы, а не валидированной модели. Формальные Lean-доказательства не заменяют эмпирическую проверку; H2b и H5 остаются открытыми этапами программы.

## Источники

### Индекс и квартиль

- SCImago: [Journal of Mathematical Psychology, SJR 2025](https://www.scimagojr.com/journalsearch.php?clean=0&q=15568&tip=sid).
- SCImago: [Cognitive Science, SJR 2025 и категории](https://www.scimagojr.com/journalsearch.php?clean=0&q=12874&tip=sid).
- SCImago: [Cognition, SJR 2025 и категории](https://www.scimagojr.com/journalsearch.php?q=12857&tip=sid).
- SCImago: [Cognitive Computation, SJR 2025 и категории](https://www.scimagojr.com/journalsearch.php?clean=0&q=19400158515&tip=sid).
- SCImago: [Computational Brain & Behavior, SJR 2025 и категории](https://www.scimagojr.com/journalsearch.php?clean=0&q=21101055723&tip=sid).
- SCImago: [Cognitive Systems Research, SJR 2025](https://www.scimagojr.com/journalsearch.php?q=12886&tip=sid).
- Проектный аудит, разделяющий CiteScore/SJR/JCR и фиксирующий ограничения публичной проверки: [journal-quartile-bases-audit.md](journal-quartile-bases-audit.md).

### Издательские scope и инструкции

- Elsevier: [Journal of Mathematical Psychology — scope и официальное описание](https://shop.elsevier.com/journals/journal-of-mathematical-psychology/0022-2496).
- Wiley: [Cognitive Science — aims, редакционные критерии и author guidelines](https://onlinelibrary.wiley.com/page/journal/15516709/homepage/forauthors.html).
- Elsevier: [Cognition — scope и официальный редакционный критерий](https://shop.elsevier.com/journals/cognition/0010-0277).
- Springer Nature: [Cognitive Computation — aims and scope](https://link.springer.com/journal/12559/aims-and-scope) и [submission guidelines](https://link.springer.com/journal/12559/submission-guidelines).
- Springer Nature: [Computational Brain & Behavior — aims and scope](https://link.springer.com/journal/42113/aims-and-scope) и [submission guidelines](https://link.springer.com/journal/42113/submission-guidelines).
- Elsevier: [Cognitive Systems Research — SJR-профиль со scope](https://www.scimagojr.com/journalsearch.php?q=12886&tip=sid).
