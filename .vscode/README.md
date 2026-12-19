# VS Code 工作区

本目录只放工作区入口和说明。打开仓库时会推荐官方 Lean 4 扩展；
不会安装扩展，也不默认替换 Lean 语言服务器或修改用户配置。

- 官方扩展与 InfoView 界面由 [vscode-lean4](https://github.com/leanprover/vscode-lean4/blob/master/lean4-infoview/README.md) 提供。
- [术语预览转接](../scripts/lean_term_preview_server.py) 在送给 Lean 的编辑缓冲区补齐导入，不写回作者文件。
- [位置映射](../scripts/lean_term_preview_protocol.py) 处理诊断、目标和定义跳转。编辑器里的源码位置与法源索引中的历史条款位置是两套坐标。
- [真实条文回归](../scripts/tests/test_lean_term_preview_real_article.py) 验证转接层与 Lean 的交互。

可选预览需要与当前代码版本配套的完整 SQLite 术语索引。转接程序以
`python3 scripts/lean_term_preview_server.py --index <索引路径> --revision <提交号> -- lean --server`
启动；这是供编辑器启动的语言服务器入口，不是让作者每次手动执行的任务。没有合格索引时继续使用普通 Lean 配置，不提交个人索引路径或临时启动参数。
